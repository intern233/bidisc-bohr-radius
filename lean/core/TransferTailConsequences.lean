import BidiscTransferLayers
import PhaseRemainder
import SupportTails

/-! The torus and weighted majorant bounds used in the support comparison. -/
open Matrix Finset Optim.BohrRadius Optim.BohrRadius.PositiveReal
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace BidiscBohr.SupportLayers
noncomputable section

theorem bidiscProduct_hasCoefficients (U : Mat) (hU : ‖U‖ ≤ 1) (v : State)
    {F : ℂ × ℂ → Mat} (hF : AnalyticOn ℂ F unitBidisc) :
    ∃ a, HasBidiscCoefficients (bidiscProduct U v F) a := by
  have hin : unitBidisc ∈ nhds ((0,0):ℂ × ℂ) := by
    apply Filter.mem_of_superset (Metric.ball_mem_nhds _ (zero_lt_one : (0:ℝ)<1))
    intro p hp
    change p ∈ Metric.ball (0:ℂ × ℂ) 1 at hp
    simpa [unitBidisc,Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] using hp
  obtain ⟨a,r,hr,h1,hs⟩ := Bidisc.FeatureGerm.exists_coefficients
    ((bidiscProduct_analytic U hU v hF).analyticAt hin)
  refine ⟨a,r,hr,h1,fun z w hz hw => (hs z w hz hw).congr_fun ?_⟩
  intro i
  simp [smul_eq_mul]; ring

/-- Full two-torus sup bound, with both torus phases free. -/
theorem torus_layer_norm (U : Mat) (hU : ‖U‖ ≤ 1) (v : State) (hv : ‖v‖ ≤ 1)
    {F : ℂ × ℂ → Mat} (hF : AnalyticOn ℂ F unitBidisc)
    (hp : ∀ p ∈ unitBidisc, (F p + star (F p)).PosSemidef)
    (hc : (F (0,0)).PosSemidef) {a : ℕ → ℕ → ℂ}
    (ha : HasBidiscCoefficients (bidiscProduct U v F) a) (d : ℕ)
    {ξ η : ℂ} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    ‖∑ p ∈ antidiagonal d, a p.1 p.2 * ξ^p.1 * η^p.2‖ ≤ 2*(F (0,0)).trace.re*(d:ℝ)^2 := by
  have hne : η ≠ 0 := norm_ne_zero_iff.mp (hη.trans_ne one_ne_zero)
  have hr : ‖ξ/η‖ ≤ 1 := by simp [hξ,hη]
  have he : (∑ p ∈ antidiagonal d, a p.1 p.2 * ξ^p.1 * η^p.2) =
      sliceCoeff a (ξ/η) d * η^d := by
    rw [sliceCoeff,Finset.sum_mul]
    apply sum_congr rfl
    intro p hp
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, pow_add, div_pow]
    field_simp [hne]
  rw [he, norm_mul, norm_pow, hη, one_pow, mul_one]
  exact slice_layer_norm U hU v hv hF hp hc ha d (ξ/η) hr

def weightedMass (a : ℕ → ℕ → ℂ) (r : ℝ) (d : ℕ) :=
  (∑ p ∈ antidiagonal d, ‖a p.1 p.2‖)*r^d

theorem weighted_tail (U : Mat) (hU : ‖U‖ ≤ 1) (v : State) (hv : ‖v‖ ≤ 1)
    {F : ℂ × ℂ → Mat} (hF : AnalyticOn ℂ F unitBidisc)
    (hp : ∀ p ∈ unitBidisc, (F p + star (F p)).PosSemidef)
    (hc : (F (0,0)).PosSemidef) {a : ℕ → ℕ → ℂ}
    (ha : HasBidiscCoefficients (bidiscProduct U v F) a)
    {r : ℝ} (hr : 0 ≤ r) (hR : r ≤ (Support.R:ℝ)) (N : ℕ) :
    let t := 2*(F (0,0)).trace.re
    Summable (weightedMass a r) ∧
    (∑' j, weightedMass a r (j+N)) ≤ t * (∑' j, Support.Kterm r (j+N)) ∧
    (∑' j, weightedMass a r j) ≤ t * (2149/1000) := by
  let t := 2*(F (0,0)).trace.re
  have ht : 0 ≤ t := mul_nonneg (by norm_num) ((norm_nonneg _).trans (psd_norm_le_trace hc))
  have hkpos (d : ℕ) : 0 ≤ Support.Kterm r d := by unfold Support.Kterm; positivity
  have hwpos (d : ℕ) : 0 ≤ weightedMass a r d :=
    mul_nonneg (sum_nonneg fun p _ => norm_nonneg _) (pow_nonneg hr _)
  have hkr (d : ℕ) : Support.Kterm r d ≤ Support.Kterm (Support.R:ℝ) d := by
    unfold Support.Kterm
    gcongr
  have hsum := Summable.of_nonneg_of_le hkpos hkr Support.comparison_K.1
  have hle (d : ℕ) : weightedMass a r d ≤ t * Support.Kterm r d := by
    unfold weightedMass Support.Kterm
    have h := mul_le_mul_of_nonneg_right (layer_energy_mass U hU v hv hF hp hc ha d).2 (pow_nonneg hr d)
    convert! h using 1; ring
  have hs := Summable.of_nonneg_of_le hwpos hle (hsum.mul_left t)
  refine ⟨hs,?_,?_⟩
  · have hsn := (summable_nat_add_iff N).mpr hs
    have hkn := (summable_nat_add_iff N).mpr hsum
    rw [← tsum_mul_left]
    exact hsn.tsum_le_tsum (fun d => hle (d+N)) (hkn.mul_left t)
  · calc
      _ ≤ ∑' j, t*Support.Kterm r j := hs.tsum_le_tsum hle (hsum.mul_left t)
      _ = t*(∑' j, Support.Kterm r j) := tsum_mul_left
      _ ≤ t*(2149/1000) := mul_le_mul_of_nonneg_left
        ((hsum.tsum_le_tsum hkr Support.comparison_K.1).trans Support.comparison_K.2.le) ht

/-- Applied degreewise nonlinear remainder, with the linear alternative
covering exactly those layers whose minimum model coefficient vanishes. -/
theorem actual_degree_remainder (U : Mat) (hU : ‖U‖ ≤ 1) (v : State) (hv : ‖v‖ ≤ 1)
    {F : ℂ × ℂ → Mat} (hF : AnalyticOn ℂ F unitBidisc)
    (hp : ∀ p ∈ unitBidisc, (F p + star (F p)).PosSemidef)
    (hc : (F (0,0)).PosSemidef) {a : ℕ → ℕ → ℂ}
    (ha : HasBidiscCoefficients (bidiscProduct U v F) a) (d : ℕ)
    (model : ℕ → ℕ → ℂ) {m t₀ : ℝ} (hm : 0 ≤ m)
    (hmodel : ∀ p ∈ antidiagonal d, m ≤ ‖model p.1 p.2‖)
    (ht₀ : 2*(F (0,0)).trace.re ≤ t₀) :
    (∑ p ∈ antidiagonal d, Support.remainder (model p.1 p.2) (a p.1 p.2)) ≤
      (2*(F (0,0)).trace.re) * (if m=0 then 2*(d:ℝ)^2*Real.sqrt (d+1)
        else min (t₀*(d:ℝ)^4/(2*m)) (2*(d:ℝ)^2*Real.sqrt (d+1))) := by
  have h := layer_energy_mass U hU v hv hF hp hc ha d
  exact Support.degree_remainder (antidiagonal d) _ _ d m _ t₀
    (mul_nonneg (by norm_num) ((norm_nonneg _).trans (psd_norm_le_trace hc)))
    ht₀ hm hmodel h.1 h.2

#print axioms bidiscProduct_hasCoefficients
#print axioms torus_layer_norm
#print axioms weighted_tail
#print axioms actual_degree_remainder
end
end BidiscBohr.SupportLayers
