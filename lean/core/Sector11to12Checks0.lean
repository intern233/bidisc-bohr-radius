import RawSectorDefs
import Sector11to12Data
namespace Bohr135.Sector.Sector11to12
open BidiscBohr.RawSector
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem v0 : controlSum data 0 ≤ cap := by decide +kernel
theorem v1 : controlSum data 1 ≤ cap := by decide +kernel
theorem v2 : controlSum data 2 ≤ cap := by decide +kernel
theorem v3 : controlSum data 3 ≤ cap := by decide +kernel
theorem v4 : controlSum data 4 ≤ cap := by decide +kernel
theorem v5 : controlSum data 5 ≤ cap := by decide +kernel
theorem v6 : controlSum data 6 ≤ cap := by decide +kernel
theorem v7 : controlSum data 7 ≤ cap := by decide +kernel
theorem v8 : controlSum data 8 ≤ cap := by decide +kernel
theorem v9 : controlSum data 9 ≤ cap := by decide +kernel
theorem v10 : controlSum data 10 ≤ cap := by decide +kernel
end Bohr135.Sector.Sector11to12
