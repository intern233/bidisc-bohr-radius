import Sector12to16Data
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Bohr135.Sector.Sector12to16
theorem s0 : ∀ j : Fin 1, squared data j (0-j.val) := by decide +kernel
theorem r1 : ∀ j : Fin 2, recurrence 12 16 data j (1-j.val) := by decide +kernel
theorem s1 : ∀ j : Fin 2, squared data j (1-j.val) := by decide +kernel
theorem r2 : ∀ j : Fin 3, recurrence 12 16 data j (2-j.val) := by decide +kernel
theorem s2 : ∀ j : Fin 3, squared data j (2-j.val) := by decide +kernel
theorem r3 : ∀ j : Fin 4, recurrence 12 16 data j (3-j.val) := by decide +kernel
theorem s3 : ∀ j : Fin 4, squared data j (3-j.val) := by decide +kernel
theorem r4 : ∀ j : Fin 5, recurrence 12 16 data j (4-j.val) := by decide +kernel
theorem s4 : ∀ j : Fin 5, squared data j (4-j.val) := by decide +kernel
theorem r5 : ∀ j : Fin 6, recurrence 12 16 data j (5-j.val) := by decide +kernel
theorem s5 : ∀ j : Fin 6, squared data j (5-j.val) := by decide +kernel
theorem r6 : ∀ j : Fin 7, recurrence 12 16 data j (6-j.val) := by decide +kernel
theorem s6 : ∀ j : Fin 7, squared data j (6-j.val) := by decide +kernel
theorem r7 : ∀ j : Fin 8, recurrence 12 16 data j (7-j.val) := by decide +kernel
theorem s7 : ∀ j : Fin 8, squared data j (7-j.val) := by decide +kernel
theorem r8 : ∀ j : Fin 9, recurrence 12 16 data j (8-j.val) := by decide +kernel
theorem s8 : ∀ j : Fin 9, squared data j (8-j.val) := by decide +kernel
theorem r9 : ∀ j : Fin 10, recurrence 12 16 data j (9-j.val) := by decide +kernel
theorem s9 : ∀ j : Fin 10, squared data j (9-j.val) := by decide +kernel
end Bohr135.Sector.Sector12to16
