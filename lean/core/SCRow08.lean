import SCKernel
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace BidiscBohr.SC
theorem bp8_0 : basisTest 8 0 := by decide +kernel
theorem ab8_0 : productTest 8 0 := by decide +kernel
theorem rt8_0 : allRates 8 0 := by decide +kernel
theorem bp8_1 : basisTest 8 1 := by decide +kernel
theorem ab8_1 : productTest 8 1 := by decide +kernel
theorem rt8_1 : allRates 8 1 := by decide +kernel
theorem bp8_2 : basisTest 8 2 := by decide +kernel
theorem ab8_2 : productTest 8 2 := by decide +kernel
theorem rt8_2 : allRates 8 2 := by decide +kernel
theorem bp8_3 : basisTest 8 3 := by decide +kernel
theorem ab8_3 : productTest 8 3 := by decide +kernel
theorem rt8_3 : allRates 8 3 := by decide +kernel
theorem bp8_4 : basisTest 8 4 := by decide +kernel
theorem ab8_4 : productTest 8 4 := by decide +kernel
theorem rt8_4 : allRates 8 4 := by decide +kernel
end BidiscBohr.SC
