import WholeCube000Defs
namespace BidiscBohr.Certificate.WholeCube000
open Frozen KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
theorem rrow36 : residRow 36 = true := by decide +kernel
theorem rrow37 : residRow 37 = true := by decide +kernel
theorem rrow38 : residRow 38 = true := by decide +kernel
end BidiscBohr.Certificate.WholeCube000
