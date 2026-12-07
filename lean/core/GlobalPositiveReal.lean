import GlobalExpansion
import CircularLower

noncomputable section
namespace Optim.BohrRadius.PositiveReal

/-- The ungrouped Taylor series of every normalized analytic positive-real
    bidisc function converges to that function at every point in the bidisc. -/
theorem global_taylor_normalized {H : ℂ × ℂ → ℂ} {b : ℕ → ℕ → ℂ}
    (hH : Normalized H) (hb : HasBidiscCoefficients H b) {z w : ℂ}
    (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    HasSum (fun i : ℕ × ℕ => b i.1 i.2*z^i.1*w^i.2) (H (z,w)) := by
  apply global_taylor_of_bounded_coeff hH.1 hb (M := 2) _ hz hw
  intro j k
  by_cases h : 0<j+k
  · exact BidiscBohr.CircularLower.individual_coeff b (BidiscBohr.CircularLower.circular_of_normalized hH hb) h
  · have hj : j = 0 := by omega
    have hk : k = 0 := by omega
    simp [hj,hk,coefficient_zero hb,hH.2.1]

#print axioms global_taylor_normalized
end Optim.BohrRadius.PositiveReal
