import SCKernel
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace BidiscBohr.SC
theorem bp9_0 : basisTest 9 0 := by decide +kernel
theorem ab9_0 : productTest 9 0 := by decide +kernel
theorem rt9_0 : allRates 9 0 := by decide +kernel
theorem bp9_1 : basisTest 9 1 := by decide +kernel
theorem ab9_1 : productTest 9 1 := by decide +kernel
theorem rt9_1 : allRates 9 1 := by decide +kernel
theorem bp9_2 : basisTest 9 2 := by decide +kernel
theorem ab9_2 : productTest 9 2 := by decide +kernel
theorem rt9_2 : allRates 9 2 := by decide +kernel
theorem bp9_3 : basisTest 9 3 := by decide +kernel
theorem ab9_3 : productTest 9 3 := by decide +kernel
theorem rt9_3 : allRates 9 3 := by decide +kernel
end BidiscBohr.SC
