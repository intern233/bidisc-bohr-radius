import ReferenceFinite
import FiniteConvolution
import SCOuterReference
import AnalyticGerm
open Matrix Finset Optim.BohrRadius Optim.BohrRadius.PositiveReal
open scoped Matrix.Norms.L2Operator ComplexOrder ComplexConjugate BigOperators
namespace BidiscBohr.Support
open SC SupportLayers
noncomputable section
private def entryLin (i j : Fin 2) : Mat →ₗ[ℂ] ℂ where
  toFun B := B i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem matrix_entry_germs {F : ℂ × ℂ → Mat} (hF : AnalyticOn ℂ F unitBidisc) :
    ∃ a : Fin 2 → Fin 2 → ℕ → ℕ → ℂ,
      (∀ i j, AnalyticOn ℂ (fun p => F p i j) unitBidisc) ∧
      ∀ i j, HasBidiscCoefficients (fun p => F p i j) (a i j) := by
  have he (i j : Fin 2) : AnalyticOn ℂ (fun p => F p i j) unitBidisc :=
    ((entryLin i j).toContinuousLinearMap.analyticOnNhd _).analyticOn.comp hF (Set.mapsTo_univ _ _)
  have hin : unitBidisc ∈ nhds ((0,0):ℂ × ℂ) := by
    apply Filter.mem_of_superset (Metric.ball_mem_nhds _ (zero_lt_one : (0:ℝ)<1))
    intro p hp
    change p ∈ Metric.ball (0:ℂ × ℂ) 1 at hp
    simpa [unitBidisc,Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] using hp
  choose a ha using fun i j => exists_bidisc_coefficients ((he i j).analyticAt hin)
  exact ⟨a,he,ha⟩

theorem phase_weight {r : ℝ} (hr : 0≤r) (j k : ℕ) : ‖rawPhase r j k‖≤r^(j+k) := by
  let c := Original.coeff referenceAngle j k
  by_cases h : c=0
  · simp [rawPhase,← show c=Original.coeff referenceAngle j k from rfl,h,pow_nonneg hr]
  · have hp : ‖c‖≠0 := norm_ne_zero_iff.mpr h
    change ‖((r^(j+k):ℝ):ℂ)*conj c / (‖c‖:ℂ)‖ ≤ _
    rw [norm_div,norm_mul,Complex.norm_conj,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg hr _),Real.norm_of_nonneg (norm_nonneg _),mul_div_cancel_right₀ _ hp]

/-- True page-nine support for every analytic accretive F with positive
semidefinite center, using its actual Taylor product at the fixed reference
rotation and state. The bound includes every degree. -/
theorem actual_reference_support {F : ℂ × ℂ → Mat} (hF : AnalyticOn ℂ F unitBidisc)
    (hp : ∀ p∈unitBidisc, (F p+star (F p)).PosSemidef) (hc : (F (0,0)).PosSemidef)
    {b : ℕ → ℕ → ℂ} (hb : HasBidiscCoefficients (bidiscProduct referenceU referenceState F) b)
    {r : ℝ} (hr : (30282450:ℝ)/100000000≤r ∧ r≤(30282530:ℝ)/100000000) :
    Summable (signedLayer b (rawPhase r)) ∧
      (53739/1000000:ℝ)*(2*(F (0,0)).trace.re) ≤ ∑' d,signedLayer b (rawPhase r) d := by
  obtain ⟨a,he,ha⟩ := matrix_entry_germs hF
  have H := finite_linear_support he ha hc.isHermitian r hr hp
  rw [moment_reindex] at H
  have hk : allConvolution a referenceProduct=b :=
    Bidisc.CoeffGram.coefficients_unique (actual_convolution _ _ canonical_outer_coefficients ha) hb
  rw [hk] at H
  have hr' : 0≤r := by linarith [hr.1]
  have Ht := actual_signed_tail _ referenceU_norm.le _ referenceState_norm.le hF hp hc hb hr'
    (by simpa only [R,Rat.cast_div,Rat.cast_ofNat] using hr.2) (rawPhase r) (phase_weight hr')
  refine ⟨Ht.1,?_⟩
  have h₁ := (abs_le.mp Ht.2.2).1
  linarith only [h₁,H]

#print axioms actual_reference_support
end
end BidiscBohr.Support
