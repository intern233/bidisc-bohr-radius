import WholeCube000Defs
namespace BidiscBohr.Certificate.WholeCube000
open Frozen KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
theorem rrow60 : residRow 60 = true := by decide +kernel
theorem rrow61 : residRow 61 = true := by decide +kernel
theorem rrow62 : residRow 62 = true := by decide +kernel
end BidiscBohr.Certificate.WholeCube000
