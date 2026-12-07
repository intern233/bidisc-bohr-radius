import CenterAnchorCertified
import LeftAnchorCertified
import RightAnchorCertified
import AnchorPeak

namespace BidiscBohr.Anchor
open Original

/-- A degree-160 center and two one-sided degree-160 evaluations of the
actual full Bohr sum. Concavity gives a derivative bound without a
termwise interval evaluation of the derivative. -/
theorem verified_anchor :
    phi lo Center.angle ≤ 1-6/(10:ℝ)^62 ∧
      (ConcaveOn ℝ coreAngles (phi lo) → DifferentiableAt ℝ (phi lo) Center.angle →
       |deriv (phi lo) Center.angle|≤1/(10:ℝ)^31) := by
  have HL : 7/(4*(10:ℝ)^33) ≤ Center.angle-Left.angle := by
    have h := angle_gap_of_halfAngle (u:=Left.t) (v:=Center.t)
      (by norm_num [Left.t,Left.tnum,Left.tden])
      (by norm_num [Left.t,Left.tnum,Left.tden,Center.t,Center.tnum,Center.tden])
      (by norm_num [Center.t,Center.tnum,Center.tden])
    exact le_trans (by norm_num [Left.t,Left.tnum,Left.tden,Center.t,Center.tnum,Center.tden]) h
  have HU : 7/(4*(10:ℝ)^33) ≤ Right.angle-Center.angle := by
    have h := angle_gap_of_halfAngle (u:=Center.t) (v:=Right.t)
      (by norm_num [Center.t,Center.tnum,Center.tden])
      (by norm_num [Right.t,Right.tnum,Right.tden,Center.t,Center.tnum,Center.tden])
      (by norm_num [Right.t,Right.tnum,Right.tden])
    exact le_trans (by norm_num [Right.t,Right.tnum,Right.tden,Center.t,Center.tnum,Center.tden]) h
  exact peak_from_three_enclosures Left.in_core Center.in_core Right.in_core HL HU
    (by simpa only [Left.total,Nat.cast_ofNat] using Left.enclosure)
    (by simpa only [Center.total,Nat.cast_ofNat] using Center.enclosure)
    (by simpa only [Right.total,Nat.cast_ofNat] using Right.enclosure)

theorem familyMaximum_lo_lt_one_of_curvature_and_exterior
    (hcurv : InnerCurvature lo) (hout : ∀ y ∈ angles, y ∉ coreAngles → phi lo y < 1) :
    familyMaximum lo < 1 := by
  have hconc : StrictConcaveOn ℝ coreAngles (phi lo) := by
    apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _)
    · exact fun t ht => (hcurv.1 t ht).continuousAt.continuousWithinAt
    · intro t ht; exact (hcurv.2 t ht).trans (by norm_num)
  exact lower_endpoint_of_anchor Center.in_core hcurv hout
    (anchor_margin_sufficient verified_anchor.1 (verified_anchor.2 hconc.concaveOn (hcurv.1 _ Center.in_core)))

#print axioms verified_anchor
end BidiscBohr.Anchor
