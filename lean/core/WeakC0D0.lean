import PureWeak
namespace BidiscBohr.PureCurve.Weak
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem w0 : checked 0 0 0 := by decide +kernel
theorem d0_0 (j : Fin 1) : checked 0 0 j := by
  have he : j.val=0 := by omega
  rw [he]; exact w0
end BidiscBohr.PureCurve.Weak
