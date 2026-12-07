import ZSwap52Data
namespace BidiscBohr.Certificate.Frozen.ZSwap52
open KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem sourceRows : modelRowMatch 52 a b=true := by decide +kernel
theorem elements : allUpTo (fun i => permuteRowMatch (a i) (b i)) 66=true := by decide +kernel
end BidiscBohr.Certificate.Frozen.ZSwap52
