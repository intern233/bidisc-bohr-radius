import RawSectorDefs
import Sector16to32Data
namespace Bohr135.Sector.Sector16to32
open BidiscBohr.RawSector
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem v0 : controlSum data 0 ≤ (99989/100000:ℚ) := by decide +kernel
theorem v1 : controlSum data 1 ≤ (99989/100000:ℚ) := by decide +kernel
theorem v2 : controlSum data 2 ≤ (99989/100000:ℚ) := by decide +kernel
theorem v3 : controlSum data 3 ≤ (99989/100000:ℚ) := by decide +kernel
theorem v4 : controlSum data 4 ≤ (99989/100000:ℚ) := by decide +kernel
theorem v5 : controlSum data 5 ≤ (99989/100000:ℚ) := by decide +kernel
theorem v6 : controlSum data 6 ≤ (99989/100000:ℚ) := by decide +kernel
theorem v7 : controlSum data 7 ≤ (99989/100000:ℚ) := by decide +kernel
theorem v8 : controlSum data 8 ≤ (99989/100000:ℚ) := by decide +kernel
theorem v9 : controlSum data 9 ≤ (99989/100000:ℚ) := by decide +kernel
theorem v10 : controlSum data 10 ≤ (99989/100000:ℚ) := by decide +kernel
end Bohr135.Sector.Sector16to32
