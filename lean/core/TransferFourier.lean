import MixedMoments
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Matrix Herglotz coefficient bounds in the Hilbert-space operator norm. -/
open MeasureTheory Matrix AddCircle Filter
open scoped Matrix.Norms.L2Operator ComplexConjugate ComplexOrder Topology
namespace BidiscBohr.SupportLayers
noncomputable section
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

theorem psd_norm_le_trace {P : Mat} (hp : P.PosSemidef) : ‖P‖ ≤ P.trace.re := by
  have ht := congrArg Complex.re hp.isHermitian.trace_eq_sum_eigenvalues
  simp only [Complex.re_sum] at ht
  rw [ht]
  conv_lhs => rw [hp.isHermitian.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hp.eigenvalues_nonneg i)).mpr
  intro i
  change ‖((hp.isHermitian.eigenvalues i : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_of_nonneg (hp.eigenvalues_nonneg i)]
  exact Finset.single_le_sum (fun j _ => hp.eigenvalues_nonneg j) (Finset.mem_univ i)

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
private abbrev Circ := AddCircle (1:ℝ)

private def waves (c : ℕ → Mat) (p : ℕ → ℤ) (x : Circ) : Mat :=
  ∑' k, fourier (p k) x • c k

private theorem unit_wave (a : ℤ) (x : Circ) : ‖fourier a x‖ = 1 := Circle.norm_coe _

private theorem waves_cont (c : ℕ → Mat) (p : ℕ → ℤ) (hc : Summable (fun k => ‖c k‖)) :
    Continuous (waves c p) :=
  continuous_tsum (fun k => (fourier (p k)).continuous.smul continuous_const) hc
    (fun k x => by simp only [norm_smul, unit_wave, one_mul]; exact le_rfl)

private theorem waves_moment (c : ℕ → Mat) (p : ℕ → ℤ) (a : ℤ)
    (hc : Summable (fun k => ‖c k‖)) :
    fourierCoeff (waves c p) a = ∑' k, if p k = a then c k else 0 := by
  let f (k : ℕ) (x : Circ) := fourier (-a+p k) x • c k
  have h₁ (k : ℕ) : Integrable (f k) haarAddCircle :=
    ((fourier (-a+p k)).continuous.smul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h₂ : Summable (fun k => ∫ x, ‖f k x‖ ∂haarAddCircle) := by
    simpa only [f, norm_smul, unit_wave, one_mul, integral_const, probReal_univ, one_smul] using hc
  have he (x : Circ) : fourier (-a) x • waves c p x = ∑' k, f k x := by
    rw [waves, ← tsum_const_smul'']
    apply tsum_congr
    intro k
    rw [smul_smul, ← fourier_add]
  simp only [fourierCoeff, he]
  rw [← integral_tsum_of_summable_integral_norm h₁ h₂]
  apply tsum_congr
  intro k
  change (∫ x : Circ, fourier (-a+p k) x • c k ∂haarAddCircle) = _
  rw [integral_smul_const, BidiscBohr.Support.mean_char]
  by_cases h : p k = a <;> simp [h, show (-a+p k=0) ↔ p k=a by omega]

private theorem coeff_bound_summable (c : ℕ → Mat) (hc : Summable (fun k => ‖c k‖))
    (hP : ∀ x : Circ, (waves c Nat.cast x + star (waves c Nat.cast x)).PosSemidef)
    {b : ℕ} (hb : 0 < b) : ‖c b‖ ≤ 2 * (c 0).trace.re := by
  let V := waves c Nat.cast
  let P := fun x => V x + star (V x)
  have hv := waves_cont c Nat.cast hc
  have hcv : Continuous V := hv
  have hcp : Continuous P := hcv.add hcv.star
  have hiV : Integrable V haarAddCircle :=
    hcv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiP : Integrable P haarAddCircle :=
    hcp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hstar (x : Circ) : star (V x) = waves (fun k => star (c k)) (fun k => -(k:ℤ)) x := by
    simp only [V,waves,tsum_star,star_smul,fourier_neg,Complex.star_def]
  have hs : Summable (fun k => ‖star (c k)‖) := by simpa using hc
  have hmoment (a : ℤ) : fourierCoeff P a =
      (∑' k : ℕ, if (k:ℤ)=a then c k else 0) +
      (∑' k : ℕ, if -(k:ℤ)=a then star (c k) else 0) := by
    change fourierCoeff (V + (fun x => star (V x))) a = _
    rw [fourierCoeff.add hiV (hcv.star.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp only [Pi.add_apply, V, waves_moment c Nat.cast a hc]
    change _ + fourierCoeff (fun x => star (V x)) a = _
    simp_rw [hstar]
    rw [waves_moment _ _ _ hs]
  have hpos := hmoment (b:ℤ)
  simp only [Int.natCast_inj, show ∀ k : ℕ, ¬(-(k:ℤ)=b) from fun k => by omega,
    if_false,tsum_zero, add_zero,tsum_ite_eq] at hpos
  have hzero := hmoment 0
  simp only [neg_eq_zero, Int.natCast_eq_zero,tsum_ite_eq] at hzero
  have hm : (∫ x, P x ∂haarAddCircle) = c 0 + star (c 0) := by
    simpa only [fourierCoeff, neg_zero, fourier_zero, one_smul] using hzero
  let L : Mat →L[ℝ] ℝ :=
    Complex.reCLM.comp (Matrix.traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap
  have htrace : (∫ x, (P x).trace.re ∂haarAddCircle) = 2*(c 0).trace.re := by
    change (∫ x, L (P x) ∂haarAddCircle) = _
    rw [L.integral_comp_comm hiP, hm]
    change (c 0 + (c 0)ᴴ).trace.re = _
    simp [Matrix.trace_conjTranspose, two_mul]
  rw [← hpos, fourierCoeff, ← htrace]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono ((hiP.fourier_smul _).norm) (L.integrable_comp hiP)
  intro x
  change ‖fourier (-(b:ℤ)) x • P x‖ ≤ (P x).trace.re
  rw [norm_smul, unit_wave, one_mul]
  exact psd_norm_le_trace (hP x)

private theorem wave_pow (x : Circ) (k : ℕ) : fourier (k:ℤ) x = fourier 1 x ^ k := by
  induction k with
  | zero => simp only [Nat.cast_zero, fourier_zero, pow_zero]
  | succ k ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

/-- The matrix Carathéodory estimate on the full open disc, including the
sharp half-weight at degree zero when the center is positive semidefinite. -/
theorem matrix_carath (F : ℂ → Mat) (c : ℕ → Mat)
    (hF : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun k => z^k • c k) (F z))
    (hp : ∀ z : ℂ, ‖z‖ < 1 → (F z + star (F z)).PosSemidef)
    (hcenter : (c 0).PosSemidef) :
    ‖c 0‖ ≤ (c 0).trace.re ∧ ∀ b : ℕ, 0 < b → ‖c b‖ ≤ 2*(c 0).trace.re := by
  refine ⟨psd_norm_le_trace hcenter, ?_⟩
  intro b hb
  have hrad (r : ℝ) (h0 : 0 < r) (h1 : r < 1) :
      r^b * ‖c b‖ ≤ 2*(c 0).trace.re := by
    have hr : ‖(r:ℂ)‖ = r := by rw [Complex.norm_real,Real.norm_of_nonneg h0.le]
    let a (k : ℕ) := (r:ℂ)^k • c k
    have hs : Summable (fun k => ‖a k‖) := (hF (r:ℂ) (hr.trans_lt h1)).summable.norm
    have he (x : Circ) : waves a Nat.cast x = F ((r:ℂ)*fourier 1 x) := by
      have hz : ‖(r:ℂ)*fourier 1 x‖ < 1 := by rwa [norm_mul, hr, unit_wave, mul_one]
      rw [← (hF _ hz).tsum_eq, waves]
      apply tsum_congr
      intro k
      simp only [a, wave_pow, smul_smul, mul_pow, mul_comm]
    have h := coeff_bound_summable a hs (fun x => by
      rw [he]
      apply hp
      rwa [norm_mul,hr,unit_wave,mul_one]) hb
    simpa [a, norm_smul, norm_pow, abs_of_pos h0] using h
  have hlim : Tendsto (fun r : ℝ => r^b * ‖c b‖) (𝓝[<] (1:ℝ)) (𝓝 (‖c b‖)) := by
    have hn : Continuous (fun r : ℝ => r^b * ‖c b‖) := by fun_prop
    simpa using (hn.tendsto (1:ℝ)).mono_left (nhdsWithin_le_nhds (s:=Set.Iio (1:ℝ)))
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono
    nhdsWithin_le_nhds] with r hr h0
  exact hrad r h0 hr

#print axioms psd_norm_le_trace
#print axioms matrix_carath
end
end BidiscBohr.SupportLayers
