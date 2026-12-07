import FamilyEnvelope
import NewmanSum
import SharpUpper

/-! Proven conclusions for the bidisc Bohr radius as defined by all bounded
holomorphic functions with their genuine Taylor coefficients. -/
namespace BidiscBohr
open Optim.BohrRadius Original PositiveReal

theorem verified_radius_results :
    (3006282829 / 10000000000 : ℝ) ≤ bohrRadius ∧
    bohrRadius < hi ∧
    (∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ familyMaximum r = 1) ∧
    bohrRadius ≤ modelRadius ∧
    (bohrRadius = modelRadius ↔ HasPositiveRealBound modelRadius) := by
  refine ⟨NewmanSum.newman_lower_bound, ?_, unique_family_root,
    bohrRadius_le_modelRadius, bohrRadius_eq_modelRadius_iff⟩
  convert Upper62Pure.upperBound using 1 <;> norm_num [hi,lowerNumerator]

#print axioms verified_radius_results
end BidiscBohr
