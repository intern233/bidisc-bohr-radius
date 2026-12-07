import PureWeak
namespace BidiscBohr.PureCurve.Weak
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem w0 : checked 0 2 0 := by decide +kernel
private theorem w1 : checked 0 2 1 := by decide +kernel
theorem d0_2 (j : Fin 3) : checked 0 2 j := by
  by_cases h0 : j.val=0
  · rw [h0]
    exact w0
  by_cases h1 : j.val=1
  · rw [h1]
    exact w1
  have he : j.val=2 := by omega
  rw [he]
  exact mirror (k:=0) (by decide +kernel) w0
end BidiscBohr.PureCurve.Weak
