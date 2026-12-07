import ADJoinFacts
import ADRawRegistry

namespace Bohr135.Axis.Difference
open BidiscBohr SC Raw.Difference
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem same_rows : registry.map (fun a => project a.val)=rows := rfl

theorem row_D (i : ℕ) (hi : i<679) (hc : 0<(Input.rowAt i).angle) {x ρ : ℝ}
    (hx : (Input.parameter (Input.rowAt i)).Inside x) (h0 : 0≤x)
    (hρ : (lowerRadius:ℝ)≤ρ ∧ ρ≤(upperRadius:ℝ)) :
    discrepancy (2*Real.arctan x) referenceAngle ρ ≤ ((toQ (Input.rowAt i).matrix:ℚ):ℝ) :=
  verified_row_registry registry same_rows i hi hc hx h0 hρ

#print axioms row_D
end Bohr135.Axis.Difference
