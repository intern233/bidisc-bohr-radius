import WholeCube000Defs
namespace BidiscBohr.Certificate.WholeCube000
open Frozen KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
theorem rrow30 : residRow 30 = true := by decide +kernel
theorem rrow31 : residRow 31 = true := by decide +kernel
theorem rrow32 : residRow 32 = true := by decide +kernel
end BidiscBohr.Certificate.WholeCube000
