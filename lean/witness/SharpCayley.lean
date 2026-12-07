import CayleyViolation
import EndpointRectangle

namespace BidiscBohr.Witness
open Optim.BohrRadius Original Anchor

/-- Page 13's explicitly specified rational half-angle and S=10^64 yield a true
Schur-class function already violating the finite rectangular Bohr inequality. -/
theorem sharp_explicit_schur :
    ∃ b : ℕ→ℕ→ℂ,
      IsSchur (scaledSchur (10^64) (fun p => 1+2*hTheta Center.angle p)) ∧
      HasBidiscCoefficients (scaledSchur (10^64) (fun p => 1+2*hTheta Center.angle p)) b ∧
      1 < finiteMajorant b hi 150 := by
  apply actual_violation (family_normalized _) (family_positive_germ _) (endpoints_ordered.1.le.trans endpoints_ordered.2.1.le)
    (by norm_num [hi,lowerNumerator]) (by norm_num) 150
  exact (by norm_num : 1+48/(10:ℝ)^64<1+2/(10:ℝ)^62).trans explicit_family_upper_rectangle

#print axioms sharp_explicit_schur
end BidiscBohr.Witness
