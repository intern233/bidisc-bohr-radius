import Sector11to12Data
namespace Bohr135.Sector.Sector11to12
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem r8 : ∀ j : Fin 9, recurrence 11 12 data j (8-j.val) := by decide +kernel
theorem s8 : ∀ j : Fin 9, squared data j (8-j.val) := by decide +kernel
theorem r9 : ∀ j : Fin 10, recurrence 11 12 data j (9-j.val) := by decide +kernel
theorem s9 : ∀ j : Fin 10, squared data j (9-j.val) := by decide +kernel
theorem r10 : ∀ j : Fin 11, recurrence 11 12 data j (10-j.val) := by decide +kernel
theorem s10 : ∀ j : Fin 11, squared data j (10-j.val) := by decide +kernel
theorem r11 : ∀ j : Fin 12, recurrence 11 12 data j (11-j.val) := by decide +kernel
theorem s11 : ∀ j : Fin 12, squared data j (11-j.val) := by decide +kernel
end Bohr135.Sector.Sector11to12
