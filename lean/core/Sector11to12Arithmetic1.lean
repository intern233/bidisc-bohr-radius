import Sector11to12Data
namespace Bohr135.Sector.Sector11to12
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem r4 : ∀ j : Fin 5, recurrence 11 12 data j (4-j.val) := by decide +kernel
theorem s4 : ∀ j : Fin 5, squared data j (4-j.val) := by decide +kernel
theorem r5 : ∀ j : Fin 6, recurrence 11 12 data j (5-j.val) := by decide +kernel
theorem s5 : ∀ j : Fin 6, squared data j (5-j.val) := by decide +kernel
theorem r6 : ∀ j : Fin 7, recurrence 11 12 data j (6-j.val) := by decide +kernel
theorem s6 : ∀ j : Fin 7, squared data j (6-j.val) := by decide +kernel
theorem r7 : ∀ j : Fin 8, recurrence 11 12 data j (7-j.val) := by decide +kernel
theorem s7 : ∀ j : Fin 8, squared data j (7-j.val) := by decide +kernel
end Bohr135.Sector.Sector11to12
