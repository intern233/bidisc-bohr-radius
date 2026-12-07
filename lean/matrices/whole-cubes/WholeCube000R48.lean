import WholeCube000Defs
namespace BidiscBohr.Certificate.WholeCube000
open Frozen KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
theorem rrow48 : residRow 48 = true := by decide +kernel
theorem rrow49 : residRow 49 = true := by decide +kernel
theorem rrow50 : residRow 50 = true := by decide +kernel
end BidiscBohr.Certificate.WholeCube000
