import ZSwap04Data
namespace BidiscBohr.Certificate.Frozen.ZSwap04
open KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem sourceRows : modelRowMatch 4 a b=true := by decide +kernel
theorem elements : allUpTo (fun i => permuteRowMatch (a i) (b i)) 66=true := by decide +kernel
end BidiscBohr.Certificate.Frozen.ZSwap04
