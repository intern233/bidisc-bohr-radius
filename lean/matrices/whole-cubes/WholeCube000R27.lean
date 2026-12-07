import WholeCube000Defs
namespace BidiscBohr.Certificate.WholeCube000
open Frozen KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
theorem rrow27 : residRow 27 = true := by decide +kernel
theorem rrow28 : residRow 28 = true := by decide +kernel
theorem rrow29 : residRow 29 = true := by decide +kernel
end BidiscBohr.Certificate.WholeCube000
