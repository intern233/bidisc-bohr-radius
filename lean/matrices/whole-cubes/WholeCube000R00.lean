import WholeCube000Defs
namespace BidiscBohr.Certificate.WholeCube000
open Frozen KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
theorem rrow00 : residRow 0 = true := by decide +kernel
theorem rrow01 : residRow 1 = true := by decide +kernel
theorem rrow02 : residRow 2 = true := by decide +kernel
end BidiscBohr.Certificate.WholeCube000
