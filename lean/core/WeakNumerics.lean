import WeakAnalysisAll
import WeakPureCertificate
namespace BidiscBohr.IntPoly
open Original
set_option maxRecDepth 100000
set_option maxHeartbeats 0
abbrev weakPacket := fromRaw PureCurve.Weak.tab
private theorem v0 : weakSum weakPacket 0 + 4/25 < -(1/10:ℚ) := by decide +kernel
private theorem v1 : weakSum weakPacket 1 + 4/25 < -(1/10:ℚ) := by decide +kernel
private theorem v2 : weakSum weakPacket 2 + 4/25 < -(1/10:ℚ) := by decide +kernel
theorem verified_weak_curvature {r : ℝ} (hr : r ∈ Set.Icc lo hi) : WeakCurvature r := by
  refine weak_from_tables (a:=weakPacket) (fun n j => row_of_raw _ n j (PureCurve.Weak.allRows n j))
    (fun c n j => weak_of_raw c n j (PureCurve.Weak.allEntries c n j)) ?_ hr
  intro c
  fin_cases c
  · exact v0
  · exact v1
  · exact v2
#print axioms verified_weak_curvature
end BidiscBohr.IntPoly
