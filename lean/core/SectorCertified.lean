import CenteredNominal
import Sector0to8Proof
import Sector8to9Proof
import Sector9to10Proof
import Sector10to12Proof
import Sector12to16Proof
import Sector16to32Proof

namespace Bohr135.Sector

theorem certified {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : Covered x :=
  cover_from_packets Sector0to8.valid Sector8to9.valid Sector9to10.valid
    Sector10to12.valid Sector12to16.valid Sector16to32.valid hx.1 hx.2

open Bohr135.Bootstrap BidiscBohr.Original Finset

/-- The complete weighted centered-family estimate in the page-seven localization. -/
theorem centered_nominal (θ : ℝ) (hθ : θ ∈ angles) :
    (certificateQ:ℝ)-1+(∑' n, familyLayer θ n) ≤ 1468731/10000000000000 :=
  centered_nominal_of_cover θ hθ (certified (halfAngle_bounds hθ))

/-- A complete implication with exactly the remaining general-model input
conditions visible in its signature. -/
theorem bootstrap_leakage (θ : ℝ) (hθ : θ ∈ angles)
    {g : ℕ → ℝ} {t : ℝ} (ht : 0≤t) (hg : ∀ n, 0≤g n)
    (hnew : ∀ n, g n ≤ 2*Real.sqrt n) (hwin : 1 ≤ ∑' n, (radiusQ:ℝ)^n*g n)
    (hcomp : t ≤ ((certificateQ:ℝ) - ∑ n ∈ range 11, (baseRadiusQ:ℝ)^n*g n) /
      (2*(414/1000)*(7/2000)*(1+998/1000)))
    (hclose : ∀ n, (weightQ n:ℝ)*g n ≤ familyLayer θ n + t*momentTerm 2 n) :
    t < 45181/1000000000 :=
  leakage_of_cover θ hθ (certified (halfAngle_bounds hθ)) ht hg hnew hwin hcomp hclose

#print axioms certified
#print axioms centered_nominal
#print axioms bootstrap_leakage
end Bohr135.Sector
