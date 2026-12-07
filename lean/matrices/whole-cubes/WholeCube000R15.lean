import WholeCube000Defs
namespace BidiscBohr.Certificate.WholeCube000
open Frozen KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
theorem rrow15 : residRow 15 = true := by decide +kernel
theorem rrow16 : residRow 16 = true := by decide +kernel
theorem rrow17 : residRow 17 = true := by decide +kernel
end BidiscBohr.Certificate.WholeCube000
