import WholeCube000Defs
namespace BidiscBohr.Certificate.WholeCube000
open Frozen KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
theorem rrow18 : residRow 18 = true := by decide +kernel
theorem rrow19 : residRow 19 = true := by decide +kernel
theorem rrow20 : residRow 20 = true := by decide +kernel
end BidiscBohr.Certificate.WholeCube000
