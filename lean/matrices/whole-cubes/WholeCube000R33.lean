import WholeCube000Defs
namespace BidiscBohr.Certificate.WholeCube000
open Frozen KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
theorem rrow33 : residRow 33 = true := by decide +kernel
theorem rrow34 : residRow 34 = true := by decide +kernel
theorem rrow35 : residRow 35 = true := by decide +kernel
end BidiscBohr.Certificate.WholeCube000
