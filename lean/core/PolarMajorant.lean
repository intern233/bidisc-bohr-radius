import PolarSupportComparison
import AxisTail

open Matrix Finset Optim.BohrRadius
open scoped Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
namespace BidiscBohr.SupportLayers
noncomputable section

def nonlinearFactor (T m : ℝ) (d : ℕ) : ℝ :=
  if m=0 then 2*(d:ℝ)^2*Real.sqrt (d+1)
  else min (T*(d:ℝ)^4/((18/10)*m)) (2*(d:ℝ)^2*Real.sqrt (d+1))

def nonlinearBudget (T r : ℝ) (m : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ range N, r^(j+1)*nonlinearFactor T (m (j+1)) (j+1)

def normRemainder (model a : ℕ → ℕ → ℂ) (r : ℝ) (d : ℕ) : ℝ :=
  r^d*∑ p ∈ antidiagonal d, Support.remainder (model p.1 p.2) (a p.1 p.2)

theorem phaseDirection_re (z y : ℂ) :
    (phaseDirection z*y).re = Support.phasePair z y := by
  rw [phaseDirection,map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,Complex.div_ofReal_re]
  rfl

theorem mass_remainder (model a : ℕ → ℕ → ℂ) (r : ℝ) (d : ℕ) :
    weightedMass (fun j k => model j k-a j k) r d-weightedMass model r d +
      signedLayer a (fun j k => (r^(j+k):ℝ)*phaseDirection (model j k)) d =
      normRemainder model a r d := by
  unfold weightedMass signedLayer normRemainder
  simp only [sum_mul,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  rw [mem_antidiagonal.mp hp,mul_assoc,Complex.re_ofReal_mul,phaseDirection_re,Support.remainder]
  ring

theorem polar_nonlinear_prefix (U : Mat) (hU : ‖U‖≤1) (v : State) (hv : ‖v‖≤1)
    {F : ℂ × ℂ → Mat} (hF : AnalyticOn ℂ F unitBidisc)
    (hp : ∀ p ∈ unitBidisc,(F p+star (F p)).PosSemidef) (hc : (F (0,0)).PosSemidef)
    {a : ℕ → ℕ → ℂ} (ha : HasBidiscCoefficients (bidiscProduct U v F) a)
    {r : ℝ} (hr : 0≤r) (c s u q x : ℝ) (hcs : c^2+s^2=1)
    (hx : 0≤x) (hx2 : x^2=u^2+q^2) (hxsmall : x ≤ 83/1000) (N : ℕ)
    (m : ℕ → ℝ) {T : ℝ} (hm : ∀ d, 1≤d → d≤N → 0≤m d)
    (hm₀ : ∀ d, 1≤d → d≤N → ∀ p ∈ antidiagonal d, m d ≤ ‖polarModelCoeff c s 0 0 p.1 p.2‖)
    (ht : 2*(F (0,0)).trace.re ≤ T) :
    (∑ d ∈ range (N+1), normRemainder (polarModelCoeff c s u q) a r d) ≤
      2*(F (0,0)).trace.re*nonlinearBudget T r m N := by
  have h0 := polar_nonlinear_degree U hU v hv hF hp hc ha c s u q x hcs hx hx2 hxsmall 0
    (m:=0) le_rfl (fun _ _ => norm_nonneg _) ht
  have hz : normRemainder (polarModelCoeff c s u q) a r 0 ≤ 0 := by
    simpa [normRemainder] using h0
  rw [Finset.sum_range_succ', nonlinearBudget,mul_sum]
  refine (add_le_add_right hz _).trans ?_
  rw [add_zero]
  apply sum_le_sum
  intro j hj
  have hj' : j+1≤N := mem_range.mp hj
  have h := polar_nonlinear_degree U hU v hv hF hp hc ha c s u q x hcs hx hx2 hxsmall (j+1)
    (hm _ (by omega) hj') (hm₀ _ (by omega) hj') ht
  change _ ≤ (2*(F (0,0)).trace.re)*(r^(j+1)*nonlinearFactor T (m (j+1)) (j+1))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg hr _)

theorem weightedMass_sub_le (model a : ℕ → ℕ → ℂ) {r : ℝ} (hr : 0≤r) (d : ℕ) :
    weightedMass (fun j k => model j k-a j k) r d ≤ weightedMass model r d+weightedMass a r d := by
  unfold weightedMass
  rw [←add_mul,←sum_add_distrib]
  exact mul_le_mul_of_nonneg_right (sum_le_sum fun p _ => norm_sub_le _ _) (pow_nonneg hr _)

/-- True polar-model majorant comparison, with the certificate's degree-ten
nonlinear budget and the actual degree-eleven transfer tail. -/
theorem polar_majorant_comparison (U : Mat) (hU : ‖U‖≤1) (v : State) (hv : ‖v‖≤1)
    {F : ℂ × ℂ → Mat} (hF : AnalyticOn ℂ F unitBidisc)
    (hp : ∀ p ∈ unitBidisc,(F p+star (F p)).PosSemidef) (hc : (F (0,0)).PosSemidef)
    {a : ℕ → ℕ → ℂ} (ha : HasBidiscCoefficients (bidiscProduct U v F) a)
    {r : ℝ} (hr : 0≤r) (hR : r≤(Support.R:ℝ)) (c s u q x : ℝ) (hcs : c^2+s^2=1)
    (hx : 0≤x) (hx2 : x^2=u^2+q^2) (hxsmall : x ≤ 83/1000)
    (m : ℕ → ℝ) {T : ℝ} (hm : ∀ d, 1≤d → d≤10 → 0≤m d)
    (hm₀ : ∀ d, 1≤d → d≤10 → ∀ p ∈ antidiagonal d, m d ≤ ‖polarModelCoeff c s 0 0 p.1 p.2‖)
    (ht : 2*(F (0,0)).trace.re ≤ T)
    (hs : Summable (weightedMass (polarModelCoeff c s u q) r)) :
    let model := polarModelCoeff c s u q
    let actual := fun j k => model j k - a j k
    let t := 2*(F (0,0)).trace.re
    Summable (weightedMass actual r) ∧
    (∑' d, weightedMass actual r d)-(∑' d, weightedMass model r d)
      ≤ t*(nonlinearBudget T r m 10 + ∑' j,Support.Kterm r (j+11))-
        truncSupport a (polarPhase r c s u q) 10 := by
  let model := polarModelCoeff c s u q
  let actual := fun j k => model j k-a j k
  let t := 2*(F (0,0)).trace.re
  let phase := polarPhase r c s u q
  have htail := weighted_tail U hU v hv hF hp hc ha hr hR 11
  have hsub (d : ℕ) := weightedMass_sub_le model a hr d
  have hactual : Summable (weightedMass actual r) :=
    Summable.of_nonneg_of_le (fun d => mul_nonneg (sum_nonneg fun p _ => norm_nonneg _) (pow_nonneg hr d))
      hsub (hs.add htail.1)
  refine ⟨hactual,?_⟩
  have hhead := polar_nonlinear_prefix U hU v hv hF hp hc ha hr c s u q x hcs hx hx2 hxsmall 10 m hm hm₀ ht
  have he : (∑ d ∈ range 11,weightedMass actual r d)-(∑ d ∈ range 11,weightedMass model r d)+
      truncSupport a phase 10 = ∑ d ∈ range 11,normRemainder model a r d := by
    simp only [truncSupport,←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl (fun d _ => mass_remainder model a r d)
  have hm11 := (summable_nat_add_iff 11).mpr hs
  have ht11 := (summable_nat_add_iff 11).mpr htail.1
  have ha11 := (summable_nat_add_iff 11).mpr hactual
  have hhi := ha11.tsum_le_tsum (fun j => hsub (j+11)) (hm11.add ht11)
  rw [hm11.tsum_add ht11] at hhi
  change (∑' d, weightedMass actual r d)-(∑' d, weightedMass model r d) ≤
    t*(nonlinearBudget T r m 10 + ∑' j,Support.Kterm r (j+11))-truncSupport a phase 10
  rw [←hactual.sum_add_tsum_nat_add 11,←hs.sum_add_tsum_nat_add 11,mul_add]
  change (∑ d ∈ range 11,normRemainder model a r d) ≤ t*nonlinearBudget T r m 10 at hhead
  linarith only [he,hhead,hhi,htail.2.1]

#print axioms polar_nonlinear_prefix
#print axioms polar_majorant_comparison
end
end BidiscBohr.SupportLayers
