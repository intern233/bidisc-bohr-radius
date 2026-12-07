import WholeCube000Defs
namespace BidiscBohr.Certificate.WholeCube000
open Frozen KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
theorem rrow39 : residRow 39 = true := by decide +kernel
theorem rrow40 : residRow 40 = true := by decide +kernel
theorem rrow41 : residRow 41 = true := by decide +kernel
end BidiscBohr.Certificate.WholeCube000
