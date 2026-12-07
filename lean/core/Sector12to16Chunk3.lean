import Sector12to16Data
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Bohr135.Sector.Sector12to16
theorem denpos : ∀ h : Fin 41, 0 < data.inv 0 0 h := by decide +kernel
theorem w0 : sumUpper data 0 < maximumQ := by decide +kernel
theorem w1 : sumUpper data 1 < maximumQ := by decide +kernel
theorem w2 : sumUpper data 2 < maximumQ := by decide +kernel
theorem w3 : sumUpper data 3 < maximumQ := by decide +kernel
theorem w4 : sumUpper data 4 < maximumQ := by decide +kernel
theorem w5 : sumUpper data 5 < maximumQ := by decide +kernel
theorem w6 : sumUpper data 6 < maximumQ := by decide +kernel
theorem w7 : sumUpper data 7 < maximumQ := by decide +kernel
theorem w8 : sumUpper data 8 < maximumQ := by decide +kernel
theorem w9 : sumUpper data 9 < maximumQ := by decide +kernel
theorem w10 : sumUpper data 10 < maximumQ := by decide +kernel
theorem w11 : sumUpper data 11 < maximumQ := by decide +kernel
theorem w12 : sumUpper data 12 < maximumQ := by decide +kernel
theorem w13 : sumUpper data 13 < maximumQ := by decide +kernel
theorem w14 : sumUpper data 14 < maximumQ := by decide +kernel
theorem w15 : sumUpper data 15 < maximumQ := by decide +kernel
theorem w16 : sumUpper data 16 < maximumQ := by decide +kernel
theorem w17 : sumUpper data 17 < maximumQ := by decide +kernel
theorem w18 : sumUpper data 18 < maximumQ := by decide +kernel
theorem w19 : sumUpper data 19 < maximumQ := by decide +kernel
theorem w20 : sumUpper data 20 < maximumQ := by decide +kernel
end Bohr135.Sector.Sector12to16
