import PolarRowClose
import AxisIndexedAngle
import AxisMaximum
import LocalAngle
import SCAngleData

open Matrix Finset Optim.BohrRadius Bohr135.Polar
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace BidiscBohr.SupportLayers
open Bohr135.Axis Bohr135.Axis.Input
noncomputable section

/-- The indexed angle cover provides an actual row at every canonical θ.
Only its registered interval data are needed after the Fourier and
analytic-to-scalar reductions. -/
theorem indexed_closure (θ : ℝ) (hθ : θ∈Original.angles) (v : State) (hv : ‖v‖=1)
    {F : ℂ × ℂ → Mat} (hF : AnalyticOn ℂ F unitBidisc)
    (hp : ∀ p ∈ unitBidisc,(F p+star (F p)).PosSemidef) (hc : (F (0,0)).PosSemidef)
    {a a₀ aRef : ℕ → ℕ → ℂ} (ha : HasBidiscCoefficients (bidiscProduct (SC.angleU θ) v F) a)
    (ha₀ : HasBidiscCoefficients (bidiscProduct (SC.angleU θ) SC.referenceState F) a₀)
    (hRef : HasBidiscCoefficients (bidiscProduct SC.referenceU SC.referenceState F) aRef)
    {r : ℝ} (hrng : 30282450/100000000 ≤ r ∧ r ≤ 30282530/100000000) (u q : ℝ) (hd : u^2+q^2≤1)
    (hY : (Bohr135.Polar.cross (v 0) (v 1)).im≤0)
    (hrot : u^2+q^2=(tau (v 0) (v 1))^2+(Bohr135.Polar.cross (v 0) (v 1)).re^2)
    (ht₀ : 2*(F (0,0)).trace.re≤1/20000)
    (hGap : ∀ i, i<679 → (parameter (rowAt i)).Inside (Bohr135.Sector.halfAngle θ) →
      (toQ (rowAt i).gap:ℝ) ≤ (Original.familyMaximum r-Original.phi r θ)/2)
    (hHard : ∀ i, i<679 → (parameter (rowAt i)).Inside (Bohr135.Sector.halfAngle θ) →
      0<(rowAt i).angle → HardLeaf (rowAt i) r θ a₀ aRef (2*(F (0,0)).trace.re)) :
    let actual := fun j k => polarModelCoeff (Real.cos θ) (Real.sin θ) u q j k-a j k
    Summable (weightedMass actual r) ∧ (∑' d,weightedMass actual r d)+(2*(F (0,0)).trace.re)/1000≤Original.familyMaximum r/2 := by
  let x := Bohr135.Sector.halfAngle θ
  have hx := Bohr135.Sector.halfAngle_bounds hθ
  have ht : 2*Real.arctan x=θ := Original.angle_from_halfAngle hθ
  obtain ⟨i,hi,hin,_⟩ := indexed_cover x hx.1 hx.2
  have hlow : (lowerRadius:ℝ) ≤ r := by simpa only [lowerRadius,Rat.cast_div,Rat.cast_ofNat] using hrng.1
  have hhigh : r ≤ (upperRadius:ℝ) := by simpa only [upperRadius,Rat.cast_div,Rat.cast_ofNat] using hrng.2
  have hg := registered_angle i hi x r hin hlow
  rw [ht] at hg
  have hG := hGap i hi hin
  rw [phi_as_energy θ r (by linarith only [hrng.1]) hhigh] at hG
  exact polar_row_closure _ (rowAt_mem _ hi) _ (SC.angleU_norm θ).le v hv hF hp hc ha ha₀ hRef
    hrng θ u q (Real.sin_nonneg_of_mem_Icc ⟨hθ.1,by linarith only [hθ.2,Real.pi_pos]⟩) hd hY hrot
    ht₀ (by linarith only [hG]) (fun _ => hg) (hHard i hi hin)

#print axioms indexed_closure
end
end BidiscBohr.SupportLayers
