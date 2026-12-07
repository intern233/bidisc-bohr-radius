import ModelJoin
import SignedModelClosure

namespace Bohr135.Sector
open BidiscBohr BidiscBohr.Original BidiscBohr.SupportLayers BidiscBohr.Certificate.Frozen
open scoped ComplexOrder MatrixOrder

theorem model_radius_window :
    30282450/100000000 ≤ modelRadius ∧ modelRadius ≤ 30282530/100000000 :=
  ⟨(by norm_num [lo,lowerNumerator] : 30282450/100000000 ≤ lo).trans certified_model_radius.1.le,
    certified_model_radius.2.le.trans (by norm_num [hi,lowerNumerator])⟩

theorem main_of_phase_and_terminal
    (hphase : ∀ u : Fin 66 → ℂ, (∀ i, ‖u i‖=1) → u 1=1 → u 2=1 → FrozenPhaseAlternative u)
    (num : TerminalNumerics) : MainStatement := by
  apply main_of_phase_and_signed hphase
  intro H c w θ t M hθ ht hT N
  have h := signed_rectangle_of_numerics num M hθ hT model_radius_window M.coeff (fun _ _ => rfl) N
  linarith only [h,ht]

theorem main_of_certificate_checks
    (hr : ∀ b, (originalResidual b).PosSemidef) (hc : ∀ b k, (originalCube b k).PosSemidef)
    (hphase : ∀ u : Fin 66 → ℂ, (∀ i, ‖u i‖=1) → u 1=1 → u 2=1 → FrozenPhaseAlternative u)
    (num : TerminalNumerics) : MainStatement := by
  apply main_of_frozen_and_signed hr hc hphase
  intro H c w θ t M hθ ht hT N
  have h := signed_rectangle_of_numerics num M hθ hT model_radius_window M.coeff (fun _ _ => rfl) N
  linarith only [h,ht]

#print axioms main_of_phase_and_terminal
#print axioms main_of_certificate_checks
end Bohr135.Sector
