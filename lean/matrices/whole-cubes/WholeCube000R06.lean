import WholeCube000Defs
namespace BidiscBohr.Certificate.WholeCube000
open Frozen KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
theorem rrow06 : residRow 6 = true := by decide +kernel
theorem rrow07 : residRow 7 = true := by decide +kernel
theorem rrow08 : residRow 8 = true := by decide +kernel
end BidiscBohr.Certificate.WholeCube000
