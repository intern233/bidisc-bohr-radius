import PureWeak
namespace BidiscBohr.PureCurve.Weak
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem w0 : checked 0 1 0 := by decide +kernel
theorem d0_1 (j : Fin 2) : checked 0 1 j := by
  by_cases h0 : j.val=0
  · rw [h0]
    exact w0
  have he : j.val=1 := by omega
  rw [he]
  exact mirror (k:=0) (by decide +kernel) w0
end BidiscBohr.PureCurve.Weak
