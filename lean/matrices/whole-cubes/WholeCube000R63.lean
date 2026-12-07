import WholeCube000Defs
namespace BidiscBohr.Certificate.WholeCube000
open Frozen KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
theorem rrow63 : residRow 63 = true := by decide +kernel
theorem rrow64 : residRow 64 = true := by decide +kernel
theorem rrow65 : residRow 65 = true := by decide +kernel
end BidiscBohr.Certificate.WholeCube000
