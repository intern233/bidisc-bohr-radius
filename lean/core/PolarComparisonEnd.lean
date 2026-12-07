import PolarModelGap
import ReferenceSupport

open Matrix Finset Optim.BohrRadius Bohr135.Polar
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace BidiscBohr.SupportLayers
noncomputable section

theorem reference_ten_lower {F : ℂ × ℂ → Mat} (hF : AnalyticOn ℂ F unitBidisc)
    (hp : ∀ p ∈ unitBidisc,(F p+star (F p)).PosSemidef) (hc : (F (0,0)).PosSemidef)
    {aRef : ℕ → ℕ → ℂ} (hRef : HasBidiscCoefficients (bidiscProduct SC.referenceU SC.referenceState F) aRef)
    {r : ℝ} (hrng : 30282450/100000000 ≤ r ∧ r ≤ 30282530/100000000) :
    let t := 2*(F (0,0)).trace.re
    (533/10000)*t-t*(∑' j,Support.Kterm r (j+11)) ≤ truncSupport aRef (SC.rawPhase r) 10 := by
  have hr : 0≤r := by linarith only [hrng.1]
  have hR : r ≤ (Support.R:ℝ) := by simpa only [Support.R,Rat.cast_div,Rat.cast_ofNat] using hrng.2
  have ht : 0≤2*(F (0,0)).trace.re := mul_nonneg (by norm_num) ((norm_nonneg _).trans (psd_norm_le_trace hc))
  have hfull := Support.actual_reference_support hF hp hc hRef hrng
  have h := weighted_tail _ SC.referenceU_norm.le _ SC.referenceState_norm.le hF hp hc hRef hr hR 11
  have hcut := (truncation_bound h.1 (signedLayer_le aRef (SC.rawPhase r) (Support.phase_weight hr)) 11).2
  have hh := (le_abs_self _).trans (hcut.trans h.2.1)
  dsimp only [truncSupport]
  linarith only [hfull.2,hh,ht]

private theorem true_tail_cost {r : ℝ} (hr : 0≤r) (hR : r≤(Support.R:ℝ)) :
    2*(∑' j,Support.Kterm r (j+11)) ≤ (Bohr135.Axis.toQ Bohr135.Axis.twiceTail:ℝ) := by
  have h := (Bohr135.Axis.actual_twice_tail hr hR).2
  have he : ∀ d, Support.Kterm r d=Bohr135.Axis.energy r d := by
    intro d
    unfold Support.Kterm Bohr135.Axis.energy
    ring
  simpa only [he] using h

/-- Coarse comparison for every polar state, before restricting to the small cap. -/
theorem polar_gross_comparison (U : Mat) (hU : ‖U‖≤1) (v : State) (hv : ‖v‖≤1)
    {F : ℂ × ℂ → Mat} (hF : AnalyticOn ℂ F unitBidisc)
    (hp : ∀ p ∈ unitBidisc,(F p+star (F p)).PosSemidef) (hc : (F (0,0)).PosSemidef)
    {a : ℕ → ℕ → ℂ} (ha : HasBidiscCoefficients (bidiscProduct U v F) a)
    {r : ℝ} (hr : 0≤r) (hR : r≤(Support.R:ℝ)) (θ u q : ℝ) (hs : 0≤Real.sin θ) (hd : u^2+q^2≤1)
    {best G : ℝ} (hG : G≤best-(∑' d,Bohr135.Axis.energyTerm r θ d)) :
    let c := Real.cos θ
    let s := Real.sin θ
    let actual := fun j k => polarModelCoeff c s u q j k-a j k
    let g := r^2*s*c^2/2
    let t := 2*(F (0,0)).trace.re
    Summable (weightedMass actual r) ∧
    (∑' d,weightedMass actual r d)-best ≤ -G-g*(u^2+q^2)+(2149/1000)*t := by
  let M := polarModelCoeff (Real.cos θ) (Real.sin θ) u q
  let A := fun j k => M j k-a j k
  obtain ⟨hm,hgap⟩ := polar_mass_gap θ u q r hr hR hs hd
  simp only [central_mass_energy] at hgap
  have hh := weighted_tail U hU v hv hF hp hc ha hr hR 0
  have hl := weightedMass_sub_le M a hr
  have hsum : Summable (weightedMass A r) := (hm.add hh.1).of_nonneg_of_le
    (fun d => mul_nonneg (sum_nonneg fun p _ => norm_nonneg _) (pow_nonneg hr _)) hl
  have hcmp := hsum.tsum_le_tsum hl (hm.add hh.1)
  rw [hm.tsum_add hh.1] at hcmp
  change (∑' d, weightedMass M r d)+_ ≤ _ at hgap
  refine ⟨hsum,?_⟩
  change (∑' d,weightedMass A r d)-best ≤ _
  linarith only [hcmp,hh.2.2,hG,hgap]

/-- Joined small-cap bound for the true Taylor product, relative to the family
maximum. The two angle-dependent inputs are the centered gap and the
degree-ten centered functional displacement. -/
theorem polar_full_comparison (U : Mat) (hU : ‖U‖≤1) (v : State) (hv : ‖v‖=1)
    {F : ℂ × ℂ → Mat} (hF : AnalyticOn ℂ F unitBidisc)
    (hp : ∀ p ∈ unitBidisc,(F p+star (F p)).PosSemidef) (hc : (F (0,0)).PosSemidef)
    {a a₀ aRef : ℕ → ℕ → ℂ} (ha : HasBidiscCoefficients (bidiscProduct U v F) a)
    (ha₀ : HasBidiscCoefficients (bidiscProduct U SC.referenceState F) a₀)
    (hRef : HasBidiscCoefficients (bidiscProduct SC.referenceU SC.referenceState F) aRef)
    {r : ℝ} (hrng : 30282450/100000000 ≤ r ∧ r ≤ 30282530/100000000)
    (θ u q x : ℝ) (hs : 0≤Real.sin θ) (hx : 0≤x) (hx2 : x^2=u^2+q^2) (hxsmall : x≤83/1000)
    (hY : (cross (v 0) (v 1)).im≤0)
    (hrot : u^2+q^2=(tau (v 0) (v 1))^2+(cross (v 0) (v 1)).re^2)
    (m : ℕ → ℝ) {T : ℝ} (hm : ∀ d, 1≤d → d≤10 → 0≤m d)
    (hm₀ : ∀ d, 1≤d → d≤10 → ∀ p ∈ antidiagonal d, m d ≤ ‖polarModelCoeff (Real.cos θ) (Real.sin θ) 0 0 p.1 p.2‖)
    (ht : 2*(F (0,0)).trace.re≤T)
    {best G D : ℝ} (hG : G≤best-(∑' d,Bohr135.Axis.energyTerm r θ d))
    (hD : |truncSupport a₀ (polarPhase r (Real.cos θ) (Real.sin θ) 0 0) 10 -
          truncSupport aRef (SC.rawPhase r) 10| ≤ (2*(F (0,0)).trace.re)*D) :
    let c := Real.cos θ
    let s := Real.sin θ
    let actual := fun j k => polarModelCoeff c s u q j k-a j k
    let g := r^2*s*c^2/2
    let t := 2*(F (0,0)).trace.re
    Summable (weightedMass actual r) ∧
      (∑' d,weightedMass actual r d)+t/1000-best ≤
        -G-g*x^2+t*(D+nonlinearBudget T r m 10+(Bohr135.Axis.toQ Bohr135.Axis.twiceTail:ℝ)-
          523/10000+(435/100)*x) := by
  let c := Real.cos θ
  let s := Real.sin θ
  let t := 2*(F (0,0)).trace.re
  have hcs : c^2+s^2=1 := Real.cos_sq_add_sin_sq _
  have hr : 0≤r := by linarith only [hrng.1]
  have hR : r ≤ (Support.R:ℝ) := by simpa only [Support.R,Rat.cast_div,Rat.cast_ofNat] using hrng.2
  have hpos : 0≤t := mul_nonneg (by norm_num) ((norm_nonneg _).trans (psd_norm_le_trace hc))
  have hd : u^2+q^2≤1 := by nlinarith only [hx2,pow_le_pow_left₀ hx hxsmall 2]
  obtain ⟨hsm,hgap⟩ := polar_mass_gap θ u q r hr hR hs hd
  rw [← hx2] at hgap
  simp only [central_mass_energy] at hgap
  have hmj := polar_majorant_comparison U hU v hv.le hF hp hc ha hr hR c s u q x hcs hx hx2 hxsmall m hm hm₀ ht hsm
  have hstate := actual_support_perturbation U hU v hv hF hp hc ha ha₀ hr hR c s u q x hcs hY hrot hx hx2 hxsmall 10
  have hbref := reference_ten_lower hF hp hc hRef hrng
  have ht11 := mul_le_mul_of_nonneg_left (true_tail_cost hr hR) hpos
  let A := fun j k => polarModelCoeff c s u q j k-a j k
  change Summable (weightedMass A r) ∧ _ at hmj ⊢
  refine ⟨hmj.1,?_⟩
  have hj := hmj.2
  change (∑' d,weightedMass A r d)-(∑' d,weightedMass (polarModelCoeff c s u q) r d) ≤
    t*(nonlinearBudget T r m 10+∑' j,Support.Kterm r (j+11))-truncSupport a (polarPhase r c s u q) 10 at hj
  change (∑' d,weightedMass (polarModelCoeff c s u q) r d) + (r^2*s*c^2/2)*x^2 ≤ _ at hgap
  change |truncSupport a₀ (polarPhase r c s 0 0) 10 - truncSupport aRef (SC.rawPhase r) 10| ≤ t*D at hD
  change (533/10000)*t-t*(∑' j,Support.Kterm r (j+11)) ≤ truncSupport aRef (SC.rawPhase r) 10 at hbref
  change |truncSupport a (polarPhase r c s u q) 10-truncSupport a₀ (polarPhase r c s 0 0) 10| ≤ (435/100)*t*x at hstate
  change (∑' d,weightedMass A r d)+t/1000-best ≤ -G-(r^2*s*c^2/2)*x^2+
    t*(D+nonlinearBudget T r m 10+(Bohr135.Axis.toQ Bohr135.Axis.twiceTail:ℝ)-523/10000+(435/100)*x)
  linarith only [hj,hgap,hG,(abs_le.mp hD).1,(abs_le.mp hstate).1,hbref,ht11]

#print axioms reference_ten_lower
#print axioms polar_gross_comparison
#print axioms polar_full_comparison
end
end BidiscBohr.SupportLayers
