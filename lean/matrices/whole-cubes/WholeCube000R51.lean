import WholeCube000Defs
namespace BidiscBohr.Certificate.WholeCube000
open Frozen KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
theorem rrow51 : residRow 51 = true := by decide +kernel
theorem rrow52 : residRow 52 = true := by decide +kernel
theorem rrow53 : residRow 53 = true := by decide +kernel
end BidiscBohr.Certificate.WholeCube000
