import DensitySpectrum
import BidiscConvolution
import ReferenceScalarTail

open Matrix Finset Optim.BohrRadius Bidisc.CoeffGram
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace BidiscBohr.SupportLayers
noncomputable section

def truncSupport (a phase : ℕ → ℕ → ℂ) (N : ℕ) :=
  ∑ d ∈ range (N+1), signedLayer a phase d

theorem trunc_bound (a phase : ℕ → ℕ → ℂ) (N : ℕ) {r k : ℝ} (_hk : 0 ≤ k)
    (hph : ∀ i j, ‖phase i j‖ ≤ k*r^(i+j)) :
    |truncSupport a phase N| ≤ k * ∑ d ∈ range (N+1), weightedMass a r d := by
  unfold truncSupport
  rw [←Real.norm_eq_abs,mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum ?_)
  intro d _
  unfold signedLayer weightedMass
  rw [sum_mul,mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum ?_)
  intro p hp
  change |(phase p.1 p.2 * a p.1 p.2).re| ≤ _
  have he := (Finset.mem_antidiagonal.mp hp : p.1+p.2=d)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul]
  simpa only [he,mul_assoc,mul_left_comm,mul_comm] using
    mul_le_mul_of_nonneg_right (hph p.1 p.2) (norm_nonneg (a p.1 p.2))

private theorem trunc_linear (a b phase : ℕ → ℕ → ℂ) (s t : ℝ) (N : ℕ) :
    truncSupport (fun j k => (s:ℂ)*a j k + (t:ℂ)*b j k) phase N =
      s*truncSupport a phase N+t*truncSupport b phase N := by
  unfold truncSupport signedLayer
  simp only [mul_add,mul_left_comm _ (s:ℂ),mul_left_comm _ (t:ℂ),Complex.add_re,
    Complex.re_ofReal_mul,Finset.sum_add_distrib,←Finset.mul_sum]

private theorem trunc_sub_left (a b phase : ℕ → ℕ → ℂ) (N : ℕ) :
    truncSupport a phase N - truncSupport b phase N =
      truncSupport (fun i j => a i j-b i j) phase N := by
  simp [truncSupport,signedLayer,mul_sub,Finset.sum_sub_distrib]

theorem trunc_sub_right (a phase ψ : ℕ → ℕ → ℂ) (N : ℕ) :
    truncSupport a phase N - truncSupport a ψ N =
      truncSupport a (fun i j => phase i j-ψ i j) N := by
  simp [truncSupport,signedLayer,sub_mul,Finset.sum_sub_distrib]

theorem pure_bound (U : Mat) (hU : ‖U‖ ≤ 1) (v : State) (hv : ‖v‖ ≤ 1)
    {F : ℂ × ℂ → Mat} (hF : AnalyticOn ℂ F unitBidisc)
    (hp : ∀ p ∈ unitBidisc,(F p+star (F p)).PosSemidef) (hc : (F (0,0)).PosSemidef)
    {a : ℕ → ℕ → ℂ} (ha : HasBidiscCoefficients (bidiscProduct U v F) a)
    {r k : ℝ} (hr : 0 ≤ r) (hR : r ≤ (Support.R:ℝ)) (hk : 0 ≤ k)
    (phase : ℕ → ℕ → ℂ) (hph : ∀ i j, ‖phase i j‖ ≤ k*r^(i+j)) (N : ℕ) :
    |truncSupport a phase N| ≤ k*((2*(F (0,0)).trace.re)*(2149/1000)) := by
  obtain ⟨hs,-,hb⟩ := weighted_tail U hU v hv hF hp hc ha hr hR 0
  have hm := hs.sum_le_tsum (range (N+1)) (fun d _ =>
    (show 0 ≤ weightedMass a r d from
      mul_nonneg (sum_nonneg fun p _ => norm_nonneg _) (pow_nonneg hr _)))
  exact (trunc_bound a phase N hk hph).trans (mul_le_mul_of_nonneg_left (hm.trans hb) hk)

private theorem spectral_difference (U : Mat) (v : State) (F : ℂ × ℂ → Mat) (p : ℂ × ℂ) :
    let h := stateHermitian v
    bidiscProduct U v F p - bidiscProduct U SC.referenceState F p =
      (h.eigenvalues 0:ℂ)*bidiscProduct U (h.eigenvectorBasis 0) F p +
      (h.eigenvalues 1:ℂ)*bidiscProduct U (h.eigenvectorBasis 1) F p := by
  let h := stateHermitian v
  let Z := coordinates p
  let R := Ring.inverse (1-Z*U)
  let M := (R*Z)*(F p*(U*R))
  have hd := spectral_density h
  rw [Fin.sum_univ_two] at hd
  have eq := congrArg (fun D : Mat => (M*D).trace) hd
  change (M*(pureDensity v-pureDensity SC.referenceState)).trace =
    (M*((h.eigenvalues 0:ℂ) • pureDensity (h.eigenvectorBasis 0) +
      (h.eigenvalues 1:ℂ) • pureDensity (h.eigenvectorBasis 1))).trace at eq
  simp only [Matrix.mul_sub,Matrix.trace_sub,Matrix.mul_add,Matrix.trace_add,
    Matrix.mul_smul, Matrix.trace_smul,smul_eq_mul,←expectation_trace] at eq
  change 2*expectation v M-2*expectation SC.referenceState M = _
  change _ = (h.eigenvalues 0:ℂ)*(2*expectation (h.eigenvectorBasis 0) M) +
    (h.eigenvalues 1:ℂ)*(2*expectation (h.eigenvectorBasis 1) M)
  linear_combination 2*eq

/-- Compare two pure states using the two eigenvectors of their density
difference. Both auxiliary states are evaluated on exactly the same F. -/
theorem state_support_displacement (U : Mat) (hU : ‖U‖ ≤ 1) (v : State)
    {F : ℂ × ℂ → Mat} (hF : AnalyticOn ℂ F unitBidisc)
    (hp : ∀ p ∈ unitBidisc,(F p+star (F p)).PosSemidef) (hc : (F (0,0)).PosSemidef)
    {a b : ℕ → ℕ → ℂ} (ha : HasBidiscCoefficients (bidiscProduct U v F) a)
    (hb : HasBidiscCoefficients (bidiscProduct U SC.referenceState F) b)
    {r : ℝ} (hr : 0≤r) (hR : r ≤ (Support.R:ℝ))
    (phase : ℕ → ℕ → ℂ) (hph : ∀ i j, ‖phase i j‖ ≤ r^(i+j)) (N : ℕ) :
    |truncSupport a phase N-truncSupport b phase N| ≤
      traceNormDelta v*((2*(F (0,0)).trace.re)*(2149/1000)) := by
  let h := stateHermitian v
  let e := h.eigenvalues
  let V := h.eigenvectorBasis
  choose c hC using (fun i => bidiscProduct_hasCoefficients U hU (V i) hF)
  have hpure (i : Fin 2) : |truncSupport (c i) phase N| ≤ (2*(F (0,0)).trace.re)*(2149/1000) := by
    have hn := V.orthonormal.norm_eq_one i
    simpa only [one_mul] using pure_bound U hU (V i) hn.le hF hp hc (hC i) hr hR
      (k:=1) zero_le_one phase (by simpa only [one_mul] using hph) N
  have hsub : HasBidiscCoefficients (fun p => bidiscProduct U v F p-bidiscProduct U SC.referenceState F p)
      (fun i j => a i j-b i j) := by simpa only [neg_one_mul,sub_eq_add_neg] using germ_add ha (germ_scale hb (-1))
  have hlin := germ_add (germ_scale (hC 0) (e 0:ℂ)) (germ_scale (hC 1) (e 1:ℂ))
  have he := coefficients_unique (germ_congr hsub (fun p _ => spectral_difference U v F p)) hlin
  rw [trunc_sub_left,he,trunc_linear]
  change _ ≤ (∑ i, |e i|)*_
  rw [Fin.sum_univ_two,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hpure 0) (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hpure 1) (abs_nonneg _)

#print axioms state_support_displacement
end
end BidiscBohr.SupportLayers
