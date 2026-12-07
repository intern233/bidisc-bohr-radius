import WholeCube000Defs
namespace BidiscBohr.Certificate.WholeCube000
open Frozen KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
theorem rrow24 : residRow 24 = true := by decide +kernel
theorem rrow25 : residRow 25 = true := by decide +kernel
theorem rrow26 : residRow 26 = true := by decide +kernel
end BidiscBohr.Certificate.WholeCube000
