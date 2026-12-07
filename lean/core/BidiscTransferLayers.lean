import TransferProduct
import FeatureGerm

/-! The actual bidisc Taylor layer of twice AFB, its Hilbert-space energy,
and the coefficient one-norm bound. -/
open Matrix Finset Optim.BohrRadius Optim.BohrRadius.PositiveReal
open BidiscBohr.CircularLower
open scoped Matrix.Norms.L2Operator ComplexOrder Polynomial
namespace BidiscBohr.SupportLayers
noncomputable section

def coordinates : (ℂ × ℂ) →ₗ[ℂ] Mat where
  toFun p := diagonal ![p.1,p.2]
  map_add' p q := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' z p := by ext i j; fin_cases i <;> fin_cases j <;> simp

theorem coordinates_norm (p : ℂ × ℂ) : ‖coordinates p‖ ≤ max ‖p.1‖ ‖p.2‖ := by
  change ‖diagonal ![p.1,p.2]‖ ≤ _
  rw [Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (le_max_left _ _))).mpr
  intro i
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

def bidiscProduct (U : Mat) (v : State) (F : ℂ × ℂ → Mat) (p : ℂ × ℂ) : ℂ :=
  let Z := coordinates p
  let R := Ring.inverse (1-Z*U)
  2 * expectation v ((R*Z)*(F p*(U*R)))

theorem bidiscProduct_analytic (U : Mat) (hU : ‖U‖ ≤ 1) (v : State)
    {F : ℂ × ℂ → Mat} (hF : AnalyticOn ℂ F unitBidisc) :
    AnalyticOn ℂ (bidiscProduct U v F) unitBidisc := by
  let Z := coordinates.toContinuousLinearMap
  have hz : AnalyticOn ℂ Z unitBidisc := Z.analyticOn _
  have hR : AnalyticOn ℂ (fun p => Ring.inverse (1-Z p*U)) unitBidisc := by
    apply (analyticOnNhd_inverse (𝕜:=ℂ)).analyticOn.comp
      (analyticOn_const.sub (hz.mul analyticOn_const))
    intro p hp
    have h : ‖Z p * U‖ < 1 := (norm_mul_le _ _).trans_lt
      (((mul_le_of_le_one_right (norm_nonneg _) hU).trans (coordinates_norm p)).trans_lt
        (max_lt hp.1 hp.2))
    change IsUnit (1-Z p*U)
    rw [← Units.val_oneSub (Z p*U) h]
    exact (Units.oneSub (Z p*U) h).isUnit
  apply analyticOn_const.mul
  exact ((expectation v).analyticOn _).comp
    ((hR.mul hz).mul (hF.mul (analyticOn_const.mul hR))) (Set.mapsTo_univ _ _)

private theorem matrix_slice_series {g : ℂ → Mat} (hg : AnalyticOn ℂ g (Metric.ball 0 1)) :
    ∃ f : ℕ → Mat, f 0 = g 0 ∧ ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => z^n • f n) (g z) := by
  obtain ⟨p, r, hp⟩ := hg.analyticAt (Metric.ball_mem_nhds 0 zero_lt_one)
  refine ⟨fun n => p n (fun _ => 1),hp.coeff_zero _,?_⟩
  intro z hz
  obtain ⟨R,hzR,hR⟩ := exists_between hz
  let R' : NNReal := ⟨R, (norm_nonneg z).trans hzR.le⟩
  have hR' : 0 < R' := by exact_mod_cast (norm_nonneg z).trans_lt hzR
  have hclosed : Metric.closedBall (0:ℂ) (R':ℝ) ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball hR
  have hbig := hp.exchange_radius ((hg.differentiableOn.mono hclosed).hasFPowerSeriesOnBall hR')
  have hin : z ∈ Metric.eball (0:ℂ) (R':ENNReal) := by
    rwa [Metric.eball_coe,Metric.mem_ball,dist_zero_right]
  have hsum := hbig.hasSum hin
  rw [zero_add] at hsum
  apply hsum.congr_fun
  intro n
  simpa only [Finset.prod_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using
    ((p n).map_smul_univ (fun _ => z) (fun _ => (1:ℂ))).symm

theorem bidiscProduct_slice (U : Mat) (v : State) (F : ℂ × ℂ → Mat) (ζ z : ℂ) :
    bidiscProduct U v F (z*ζ,z) =
      sliceProduct (coordinates (ζ,1)) U v (fun x => F (x*ζ,x)) z := by
  have he : coordinates (z*ζ,z) = z • coordinates (ζ,1) := by
    rw [← coordinates.map_smul]; congr 1; ext <;> simp
  simp only [bidiscProduct,sliceProduct,he,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul]
  ring

/-- The uniform bound on the genuine degree-d polynomial, obtained for the
Taylor germ of the bidisc product itself. -/
theorem slice_layer_norm (U : Mat) (hU : ‖U‖ ≤ 1) (v : State) (hv : ‖v‖ ≤ 1)
    {F : ℂ × ℂ → Mat} (hF : AnalyticOn ℂ F unitBidisc)
    (hp : ∀ p ∈ unitBidisc, (F p + star (F p)).PosSemidef)
    (hc : (F (0,0)).PosSemidef) {a : ℕ → ℕ → ℂ}
    (ha : HasBidiscCoefficients (bidiscProduct U v F) a) (d : ℕ) (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) :
    ‖sliceCoeff a ζ d‖ ≤ 2*(F (0,0)).trace.re*(d:ℝ)^2 := by
  let Z := coordinates (ζ,1)
  have hZ : ‖Z‖ ≤ 1 := (coordinates_norm _).trans (max_le hζ (by simp))
  let g := fun z : ℂ => F (z*ζ,z)
  have hmap : Set.MapsTo (fun z : ℂ => (z*ζ,z)) (Metric.ball 0 1) unitBidisc := by
    intro z hz
    rw [Metric.mem_ball,dist_zero_right] at hz
    exact ⟨by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hζ).trans_lt hz, hz⟩
  have hg : AnalyticOn ℂ g (Metric.ball 0 1) :=
    hF.comp ((analyticOn_id.mul analyticOn_const).prod analyticOn_id) hmap
  obtain ⟨f,hcenter,hseries⟩ := matrix_slice_series hg
  have hzero : f 0 = F (0,0) := by simpa [g] using hcenter
  have hprod (z : ℂ) (hz : ‖z‖ < 1) :
      HasSum (fun n => productCoeffs Z U v f n * z^n) (bidiscProduct U v F (z*ζ,z)) := by
    rw [bidiscProduct_slice]
    exact product_series _ _ hZ hU v g f hz (hseries z hz)
  have hentry := FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    ((Bidisc.CoeffGram.scalar_series (q:=1) zero_lt_one (fun z hz =>
      slice_hasSum (bidiscProduct_analytic U hU v hF) ha hζ hz)).eq_formalMultilinearSeries
      (Bidisc.CoeffGram.scalar_series zero_lt_one hprod))
  rw [congrFun hentry d, ← hzero]
  apply actual_product_norm Z U hZ hU v hv g f hseries _ (hzero ▸ hc)
  intro z hz
  exact hp _ (hmap (by simpa [Metric.mem_ball,dist_zero_right] using hz))

private theorem parseval_layer (a : ℕ → ℕ → ℂ) (d : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖sliceCoeff a ζ d‖ ≤ M) :
    (∑ p ∈ antidiagonal d, ‖a p.1 p.2‖^2) ≤ M^2 ∧
    (∑ p ∈ antidiagonal d, ‖a p.1 p.2‖) ≤ M*Real.sqrt (d+1) := by
  let P := layer a d
  have hcoeff (j : ℕ) (hj : j ≤ d) : P.coeff j = a j (d-j) := by
    simpa only [P,Nat.add_sub_of_le hj] using layer_coeff a j (d-j)
  have hL : (∑ j ∈ P.support, ‖P.coeff j‖^2) ≤ M^2 := by
    rw [Polynomial.sum_sq_norm_coeff_eq_circleAverage]
    apply Real.circleAverage_mono_on_of_le_circle
    · exact ((P.continuous.norm.pow 2).continuousOn).circleIntegrable (by norm_num)
    · intro ζ hζ
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      rw [show P.eval ζ = sliceCoeff a ζ d from layer_eval a d ζ]
      apply hs
      simpa [Metric.mem_sphere,dist_zero_right] using hζ
  have hsub : P.support ⊆ range (d+1) := by
    intro j hj
    by_contra hj'
    have hzero : P.coeff j = 0 := by
      simp [P,layer,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,hj']
    exact Polynomial.mem_support_iff.mp hj hzero
  have hsum : (∑ j ∈ range (d+1), ‖a j (d-j)‖^2) ≤ M^2 := calc
    _ = ∑ j ∈ range (d+1), ‖P.coeff j‖^2 := by
      apply sum_congr rfl
      intro j hj
      rw [hcoeff _ (Nat.lt_succ_iff.mp (mem_range.mp hj))]
    _ = ∑ j ∈ P.support, ‖P.coeff j‖^2 := by
      symm
      apply sum_subset hsub
      intro j _ hj
      simp [Polynomial.notMem_support_iff.mp hj]
    _ ≤ M^2 := hL
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine ⟨hsum, ?_⟩
  have hcs := sum_mul_sq_le_sq_mul_sq (range (d+1)) (fun _ => (1:ℝ)) (fun j => ‖a j (d-j)‖)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_succ] at hcs
  apply le_of_sq_le_sq _ (mul_nonneg hM (Real.sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact hcs.trans (by rw [mul_comm (M^2)]; gcongr)

/-- Squared coefficient energy and coefficient one-norm of every homogeneous
layer of the actual scalar resolvent difference. -/
theorem layer_energy_mass (U : Mat) (hU : ‖U‖ ≤ 1) (v : State) (hv : ‖v‖ ≤ 1)
    {F : ℂ × ℂ → Mat} (hF : AnalyticOn ℂ F unitBidisc)
    (hp : ∀ p ∈ unitBidisc, (F p + star (F p)).PosSemidef)
    (hc : (F (0,0)).PosSemidef) {a : ℕ → ℕ → ℂ}
    (ha : HasBidiscCoefficients (bidiscProduct U v F) a) (d : ℕ) :
    let t := 2*(F (0,0)).trace.re
    (∑ p ∈ antidiagonal d, ‖a p.1 p.2‖^2) ≤ t^2*(d:ℝ)^4 ∧
    (∑ p ∈ antidiagonal d, ‖a p.1 p.2‖) ≤ t*(d:ℝ)^2 * Real.sqrt (d+1) := by
  have ht : 0 ≤ (F (0,0)).trace.re := (norm_nonneg _).trans (psd_norm_le_trace hc)
  have h := parseval_layer a d (M:=2*(F (0,0)).trace.re*(d:ℝ)^2) (by positivity)
    (fun ζ hζ => slice_layer_norm U hU v hv hF hp hc ha d ζ hζ.le)
  exact ⟨h.1.trans_eq (by ring),h.2⟩

#print axioms slice_layer_norm
#print axioms layer_energy_mass
end
end BidiscBohr.SupportLayers
