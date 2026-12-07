import WholeCube000Defs
namespace BidiscBohr.Certificate.WholeCube000
open Frozen KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
theorem rrow21 : residRow 21 = true := by decide +kernel
theorem rrow22 : residRow 22 = true := by decide +kernel
theorem rrow23 : residRow 23 = true := by decide +kernel
end BidiscBohr.Certificate.WholeCube000
