import RawSectorDefs
import Sector11to12Data
namespace Bohr135.Sector.Sector11to12
open BidiscBohr.RawSector
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem v33 : controlSum data 33 ≤ cap := by decide +kernel
theorem v34 : controlSum data 34 ≤ cap := by decide +kernel
theorem v35 : controlSum data 35 ≤ cap := by decide +kernel
theorem v36 : controlSum data 36 ≤ cap := by decide +kernel
theorem v37 : controlSum data 37 ≤ cap := by decide +kernel
theorem v38 : controlSum data 38 ≤ cap := by decide +kernel
theorem v39 : controlSum data 39 ≤ cap := by decide +kernel
theorem v40 : controlSum data 40 ≤ cap := by decide +kernel
end Bohr135.Sector.Sector11to12
