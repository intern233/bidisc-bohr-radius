import WholeCube000Defs
namespace BidiscBohr.Certificate.WholeCube000
open Frozen KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
theorem rrow54 : residRow 54 = true := by decide +kernel
theorem rrow55 : residRow 55 = true := by decide +kernel
theorem rrow56 : residRow 56 = true := by decide +kernel
end BidiscBohr.Certificate.WholeCube000
