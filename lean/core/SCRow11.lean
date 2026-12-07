import SCKernel
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace BidiscBohr.SC
theorem bp11_0 : basisTest 11 0 := by decide +kernel
theorem ab11_0 : productTest 11 0 := by decide +kernel
theorem rt11_0 : allRates 11 0 := by decide +kernel
theorem bp11_1 : basisTest 11 1 := by decide +kernel
theorem ab11_1 : productTest 11 1 := by decide +kernel
theorem rt11_1 : allRates 11 1 := by decide +kernel
end BidiscBohr.SC
