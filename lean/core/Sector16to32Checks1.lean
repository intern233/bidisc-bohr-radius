import RawSectorDefs
import Sector16to32Data
namespace Bohr135.Sector.Sector16to32
open BidiscBohr.RawSector
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem v11 : controlSum data 11 ≤ (99989/100000:ℚ) := by decide +kernel
theorem v12 : controlSum data 12 ≤ (99989/100000:ℚ) := by decide +kernel
theorem v13 : controlSum data 13 ≤ (99989/100000:ℚ) := by decide +kernel
theorem v14 : controlSum data 14 ≤ (99989/100000:ℚ) := by decide +kernel
theorem v15 : controlSum data 15 ≤ (99989/100000:ℚ) := by decide +kernel
theorem v16 : controlSum data 16 ≤ (99989/100000:ℚ) := by decide +kernel
theorem v17 : controlSum data 17 ≤ (99989/100000:ℚ) := by decide +kernel
theorem v18 : controlSum data 18 ≤ (99989/100000:ℚ) := by decide +kernel
theorem v19 : controlSum data 19 ≤ (99989/100000:ℚ) := by decide +kernel
theorem v20 : controlSum data 20 ≤ (99989/100000:ℚ) := by decide +kernel
theorem v21 : controlSum data 21 ≤ (99989/100000:ℚ) := by decide +kernel
end Bohr135.Sector.Sector16to32
