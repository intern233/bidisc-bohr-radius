import WholeCube064FastSource
namespace BidiscBohr.Certificate.WholeCube064
open Frozen KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
theorem original_words : sourceWordsValid=true := by decide +kernel
theorem candidate_words : outputWordsValid=true := by decide +kernel
theorem every_row : allUpTo rowCheck 66=true := by decide +kernel
end BidiscBohr.Certificate.WholeCube064
