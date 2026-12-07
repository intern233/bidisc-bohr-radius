import RawSectorDefs
import Sector11to12Data
namespace Bohr135.Sector.Sector11to12
open BidiscBohr.RawSector
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem v22 : controlSum data 22 ≤ cap := by decide +kernel
theorem v23 : controlSum data 23 ≤ cap := by decide +kernel
theorem v24 : controlSum data 24 ≤ cap := by decide +kernel
theorem v25 : controlSum data 25 ≤ cap := by decide +kernel
theorem v26 : controlSum data 26 ≤ cap := by decide +kernel
theorem v27 : controlSum data 27 ≤ cap := by decide +kernel
theorem v28 : controlSum data 28 ≤ cap := by decide +kernel
theorem v29 : controlSum data 29 ≤ cap := by decide +kernel
theorem v30 : controlSum data 30 ≤ cap := by decide +kernel
theorem v31 : controlSum data 31 ≤ cap := by decide +kernel
theorem v32 : controlSum data 32 ≤ cap := by decide +kernel
end Bohr135.Sector.Sector11to12
