import WholeCube000Defs
namespace BidiscBohr.Certificate.WholeCube000
open Frozen KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
theorem rrow45 : residRow 45 = true := by decide +kernel
theorem rrow46 : residRow 46 = true := by decide +kernel
theorem rrow47 : residRow 47 = true := by decide +kernel
end BidiscBohr.Certificate.WholeCube000
