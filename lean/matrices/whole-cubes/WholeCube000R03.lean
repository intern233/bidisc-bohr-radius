import WholeCube000Defs
namespace BidiscBohr.Certificate.WholeCube000
open Frozen KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
theorem rrow03 : residRow 3 = true := by decide +kernel
theorem rrow04 : residRow 4 = true := by decide +kernel
theorem rrow05 : residRow 5 = true := by decide +kernel
end BidiscBohr.Certificate.WholeCube000
