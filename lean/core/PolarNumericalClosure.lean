import PolarIndexedClose
import ADTrueSupport

open Matrix Finset Optim.BohrRadius
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace BidiscBohr.SupportLayers
open Bohr135.Axis Bohr135.Axis.Input
noncomputable section

/-- Semantic interval conclusions for a single selected leaf. Matrix
discrepancy and lower moduli are needed only in the hard leaves. -/
def LeafBounds (i : ℕ) (θ r : ℝ) : Prop :=
  let row := rowAt i
  (toQ row.gap:ℝ) ≤ (Original.familyMaximum r-Original.phi r θ)/2 ∧
  (0<row.angle → ∃ m : ℕ → ℝ,
    (∀ d, 1≤d → d≤10 → 0≤m d) ∧
    (∀ d, 1≤d → d≤10 → ∀ p ∈ antidiagonal d,
      m d ≤ ‖polarModelCoeff (Real.cos θ) (Real.sin θ) 0 0 p.1 p.2‖) ∧
    nonlinearBudget (1/20000) r m 10 ≤ (toQ row.nonlinear:ℝ) ∧
    Difference.discrepancy θ SC.referenceAngle r ≤ (toQ row.matrix:ℝ))

def TerminalNumerics : Prop :=
  ∀ i, i<679 → ∀ θ ∈ Original.angles, (parameter (rowAt i)).Inside (Bohr135.Sector.halfAngle θ) →
    ∀ r : ℝ, (lowerRadius:ℝ)≤r → r≤(upperRadius:ℝ) → LeafBounds i θ r

/-- The exact polar transfer satisfies the family maximum at every angle and
at every certified radius, provided each checked leaf encloses its four
numerical quantities. This uses the actual centered functional comparison. -/
theorem true_transfer_of_numerics (num : TerminalNumerics) (θ : ℝ) (hθ : θ∈Original.angles)
    (v : State) (hv : ‖v‖=1)
    {F : ℂ × ℂ → Mat} (hF : AnalyticOn ℂ F unitBidisc)
    (hp : ∀ p ∈ unitBidisc,(F p+star (F p)).PosSemidef) (hc : (F (0,0)).PosSemidef)
    {a : ℕ → ℕ → ℂ} (ha : HasBidiscCoefficients (bidiscProduct (SC.angleU θ) v F) a)
    {r : ℝ} (hrng : 30282450/100000000 ≤ r ∧ r ≤ 30282530/100000000)
    (u q : ℝ) (hd : u^2+q^2≤1)
    (hY : (Bohr135.Polar.cross (v 0) (v 1)).im≤0)
    (hrot : u^2+q^2=(Bohr135.Polar.tau (v 0) (v 1))^2+(Bohr135.Polar.cross (v 0) (v 1)).re^2)
    (ht₀ : 2*(F (0,0)).trace.re≤1/20000) :
    let actual := fun j k => polarModelCoeff (Real.cos θ) (Real.sin θ) u q j k-a j k
    Summable (weightedMass actual r) ∧ (∑' d,weightedMass actual r d)+(2*(F (0,0)).trace.re)/1000≤Original.familyMaximum r/2 := by
  obtain ⟨b,hb⟩ := bidiscProduct_hasCoefficients (SC.angleU θ) (SC.angleU_norm θ).le SC.referenceState hF
  obtain ⟨b',hb'⟩ := bidiscProduct_hasCoefficients SC.referenceU SC.referenceU_norm.le SC.referenceState hF
  have ht : 0 ≤ 2*(F (0,0)).trace.re := mul_nonneg (by norm_num) ((norm_nonneg _).trans (psd_norm_le_trace hc))
  have hlow : (lowerRadius:ℝ) ≤ r := by simpa only [lowerRadius,Rat.cast_div,Rat.cast_ofNat] using hrng.1
  have hhigh : r ≤ (upperRadius:ℝ) := by simpa only [upperRadius,Rat.cast_div,Rat.cast_ofNat] using hrng.2
  have hD := Difference.actual_D hF hp hc θ r hb hb'
  apply indexed_closure θ hθ v hv hF hp hc ha hb hb' hrng u q hd hY hrot ht₀
    (fun i hi hin => (num i hi θ hθ hin r hlow hhigh).1)
  intro i hi hin hh
  obtain ⟨m,hm,hm₀,hB,hDr⟩ := (num i hi θ hθ hin r hlow hhigh).2 hh
  exact ⟨m,hm,hm₀,hB,hD.trans (mul_le_mul_of_nonneg_left hDr ht)⟩

#print axioms true_transfer_of_numerics
end
end BidiscBohr.SupportLayers
