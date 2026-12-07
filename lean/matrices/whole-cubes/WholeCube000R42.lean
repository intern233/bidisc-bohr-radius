import WholeCube000Defs
namespace BidiscBohr.Certificate.WholeCube000
open Frozen KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
theorem rrow42 : residRow 42 = true := by decide +kernel
theorem rrow43 : residRow 43 = true := by decide +kernel
theorem rrow44 : residRow 44 = true := by decide +kernel
end BidiscBohr.Certificate.WholeCube000
