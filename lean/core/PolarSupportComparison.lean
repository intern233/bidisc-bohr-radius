import StateFunctional

open Matrix Finset Optim.BohrRadius Bohr135.Polar
open scoped Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
namespace BidiscBohr.SupportLayers
noncomputable section

def polarPhase (r c s u q : ℝ) (j k : ℕ) : ℂ :=
  (r^(j+k):ℝ) * phaseDirection (polarModelCoeff c s u q j k)

theorem polar_modulus_lower (c s u q x : ℝ) (hcs : c^2+s^2=1)
    (hx : 0 ≤ x) (hx2 : x^2=u^2+q^2) (hxsmall : x ≤ 83/1000) (j k : ℕ) :
    (9/10)*‖polarModelCoeff c s 0 0 j k‖ ≤ ‖polarModelCoeff c s u q j k‖ := by
  obtain ⟨_,_,_,_,hg,_⟩ := cap_geometry u q x hx hx2 hxsmall
  have h := (polar_relative c s u q hcs j k).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  have he := norm_sub_norm_le (polarModelCoeff c s 0 0 j k) (polarModelCoeff c s u q j k)
  rw [norm_sub_rev] at he
  linarith only [h,he,norm_nonneg (polarModelCoeff c s 0 0 j k)]

/-- The support perturbation has the stated 4.35 coefficient for the
central state. The Bloch identity in the hypotheses works in either polar
coordinate rotation. -/
theorem actual_support_perturbation (U : Mat) (hU : ‖U‖ ≤ 1) (v : State) (hv : ‖v‖=1)
    {F : ℂ × ℂ → Mat} (hF : AnalyticOn ℂ F unitBidisc)
    (hp : ∀ p ∈ unitBidisc,(F p+star (F p)).PosSemidef) (hc : (F (0,0)).PosSemidef)
    {a a₀ : ℕ → ℕ → ℂ} (ha : HasBidiscCoefficients (bidiscProduct U v F) a)
    (ha₀ : HasBidiscCoefficients (bidiscProduct U SC.referenceState F) a₀)
    {r : ℝ} (hr : 0≤r) (hR : r≤(Support.R:ℝ)) (c s u q x : ℝ) (hcs : c^2+s^2=1)
    (hY : (cross (v 0) (v 1)).im ≤ 0)
    (hrot : u^2+q^2=(tau (v 0) (v 1))^2+(cross (v 0) (v 1)).re^2)
    (hx : 0≤x) (hx2 : x^2=u^2+q^2) (hxsmall : x ≤ 83/1000) (N : ℕ) :
    |truncSupport a (polarPhase r c s u q) N - truncSupport a₀ (polarPhase r c s 0 0) N| ≤
      (435/100)*(2*(F (0,0)).trace.re)*x := by
  let φ := polarPhase r c s u q
  let ψ := polarPhase r c s 0 0
  let b := 1-Real.sqrt (1-u^2-q^2)
  let γ := Real.sqrt (u^2+b^2)
  let w := Real.sqrt (x^2+b^2)
  let t := 2*(F (0,0)).trace.re
  have ht : 0 ≤ t := mul_nonneg (by norm_num) ((norm_nonneg _).trans (psd_norm_le_trace hc))
  obtain ⟨_,_,hw,hg,hg',hβ⟩ := cap_geometry u q x hx hx2 hxsmall
  have htrace : traceNormDelta v = w := by
    let U' := Bohr135.Polar.u c s (v 0) (v 1)
    let Q' := Bohr135.Polar.q c s (v 0) (v 1)
    have hs : U'^2+Q'^2=u^2+q^2 := by
      rw [hrot]; unfold U' Q' Bohr135.Polar.u Bohr135.Polar.q
      linear_combination ((tau (v 0) (v 1))^2+ (cross (v 0) (v 1)).re^2)*hcs
    have he := traceNormDelta_bloch c s hcs v hv hY
    change traceNormDelta v = Real.sqrt (U'^2+Q'^2+(1-Real.sqrt (1-U'^2-Q'^2))^2) at he
    rw [show 1-U'^2-Q'^2=1-u^2-q^2 by linarith,hs,← hx2] at he
    exact he
  have hφ (j k : ℕ) : ‖φ j k‖ ≤ r^(j+k) := by
    dsimp only [φ,polarPhase]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg hr _)]
    exact mul_le_of_le_one_right (pow_nonneg hr _) (phaseDirection_le_one _)
  have hdiff (j k : ℕ) : ‖φ j k-ψ j k‖ ≤ beta γ*r^(j+k) := by
    dsimp only [φ,ψ,polarPhase]
    rw [← mul_sub,norm_mul, Complex.norm_real,Real.norm_of_nonneg (pow_nonneg hr _),mul_comm]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
    exact phase_chord (Real.sqrt_nonneg _) (by dsimp only [γ,b]; linarith)
      (polar_relative c s u q hcs j k)
  have hst := state_support_displacement U hU v hF hp hc ha ha₀ hr hR φ hφ N
  rw [htrace] at hst
  have hphase : |truncSupport a₀ φ N-truncSupport a₀ ψ N| ≤ beta γ*(t*(2149/1000)) := by
    rw [trunc_sub_right]
    exact pure_bound U hU SC.referenceState SC.referenceState_norm.le hF hp hc ha₀ hr hR
      (Real.sqrt_nonneg _) _ hdiff N
  have hcst : (w+beta γ)*(2149/1000) ≤ (435/100)*x := by
    change w ≤ (1001/1000)*x at hw
    change γ ≤ w at hg
    change beta γ ≤ (1001/1000)*γ at hβ
    linarith only [hw,hg,hβ,hx]
  calc
    _ ≤ |truncSupport a φ N-truncSupport a₀ φ N| + |truncSupport a₀ φ N-truncSupport a₀ ψ N| :=
      abs_sub_le _ _ _
    _ ≤ w*(t*(2149/1000)) + beta γ*(t*(2149/1000)) := add_le_add hst hphase
    _ = t*((w+beta γ)*(2149/1000)) := by ring
    _ ≤ t*((435/100)*x) := mul_le_mul_of_nonneg_left hcst ht
    _ = _ := by ring

/-- Actual nonlinear remainder for centered lower moduli m₀, with the
division-free branch at m₀=0. -/
theorem polar_nonlinear_degree (U : Mat) (hU : ‖U‖≤1) (v : State) (hv : ‖v‖≤1)
    {F : ℂ × ℂ → Mat} (hF : AnalyticOn ℂ F unitBidisc)
    (hp : ∀ p ∈ unitBidisc,(F p+star (F p)).PosSemidef) (hc : (F (0,0)).PosSemidef)
    {a : ℕ → ℕ → ℂ} (ha : HasBidiscCoefficients (bidiscProduct U v F) a)
    (c s u q x : ℝ) (hcs : c^2+s^2=1) (hx : 0≤x) (hx2 : x^2=u^2+q^2)
    (hxsmall : x ≤ 83/1000) (d : ℕ) {m t₀ : ℝ} (hm : 0≤m)
    (hm₀ : ∀ p ∈ antidiagonal d, m ≤ ‖polarModelCoeff c s 0 0 p.1 p.2‖)
    (ht : 2*(F (0,0)).trace.re ≤ t₀) :
    (∑ p ∈ antidiagonal d, Support.remainder (polarModelCoeff c s u q p.1 p.2) (a p.1 p.2)) ≤
      (2*(F (0,0)).trace.re)*(if m=0 then 2*(d:ℝ)^2*Real.sqrt (d+1)
        else min (t₀*(d:ℝ)^4/((18/10)*m)) (2*(d:ℝ)^2*Real.sqrt (d+1))) := by
  have h := actual_degree_remainder U hU v hv hF hp hc ha d (polarModelCoeff c s u q)
    (m:=(9/10)*m) (by positivity) (fun p hp =>
      (mul_le_mul_of_nonneg_left (hm₀ p hp) (by norm_num)).trans
        (polar_modulus_lower c s u q x hcs hx hx2 hxsmall p.1 p.2)) ht
  rw [show 2*((9/10)*m)=(18/10)*m by ring] at h
  simpa only [mul_eq_zero,show ¬((9/10:ℝ)=0) by norm_num,false_or] using h

#print axioms actual_support_perturbation
#print axioms polar_nonlinear_degree
end
end BidiscBohr.SupportLayers
