import SCKernel
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace BidiscBohr.SC
theorem bp12_0 : basisTest 12 0 := by decide +kernel
theorem ab12_0 : productTest 12 0 := by decide +kernel
theorem rt12_0 : allRates 12 0 := by decide +kernel
end BidiscBohr.SC
