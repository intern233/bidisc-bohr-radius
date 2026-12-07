import RawSectorDefs
import Sector11to12Data
namespace Bohr135.Sector.Sector11to12
open BidiscBohr.RawSector
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem v11 : controlSum data 11 ≤ cap := by decide +kernel
theorem v12 : controlSum data 12 ≤ cap := by decide +kernel
theorem v13 : controlSum data 13 ≤ cap := by decide +kernel
theorem v14 : controlSum data 14 ≤ cap := by decide +kernel
theorem v15 : controlSum data 15 ≤ cap := by decide +kernel
theorem v16 : controlSum data 16 ≤ cap := by decide +kernel
theorem v17 : controlSum data 17 ≤ cap := by decide +kernel
theorem v18 : controlSum data 18 ≤ cap := by decide +kernel
theorem v19 : controlSum data 19 ≤ cap := by decide +kernel
theorem v20 : controlSum data 20 ≤ cap := by decide +kernel
theorem v21 : controlSum data 21 ≤ cap := by decide +kernel
end Bohr135.Sector.Sector11to12
