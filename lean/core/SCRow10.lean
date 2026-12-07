import SCKernel
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace BidiscBohr.SC
theorem bp10_0 : basisTest 10 0 := by decide +kernel
theorem ab10_0 : productTest 10 0 := by decide +kernel
theorem rt10_0 : allRates 10 0 := by decide +kernel
theorem bp10_1 : basisTest 10 1 := by decide +kernel
theorem ab10_1 : productTest 10 1 := by decide +kernel
theorem rt10_1 : allRates 10 1 := by decide +kernel
theorem bp10_2 : basisTest 10 2 := by decide +kernel
theorem ab10_2 : productTest 10 2 := by decide +kernel
theorem rt10_2 : allRates 10 2 := by decide +kernel
end BidiscBohr.SC
