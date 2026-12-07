import WholeCube000Defs
namespace BidiscBohr.Certificate.WholeCube000
open Frozen KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
theorem rrow12 : residRow 12 = true := by decide +kernel
theorem rrow13 : residRow 13 = true := by decide +kernel
theorem rrow14 : residRow 14 = true := by decide +kernel
end BidiscBohr.Certificate.WholeCube000
