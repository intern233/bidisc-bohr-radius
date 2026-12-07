import Sector10to11Data
namespace Bohr135.Sector.Sector10to11
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem s0 : ∀ j : Fin 1, squared data j (0-j.val) := by decide +kernel
theorem r1 : ∀ j : Fin 2, recurrence 10 11 data j (1-j.val) := by decide +kernel
theorem s1 : ∀ j : Fin 2, squared data j (1-j.val) := by decide +kernel
theorem r2 : ∀ j : Fin 3, recurrence 10 11 data j (2-j.val) := by decide +kernel
theorem s2 : ∀ j : Fin 3, squared data j (2-j.val) := by decide +kernel
theorem r3 : ∀ j : Fin 4, recurrence 10 11 data j (3-j.val) := by decide +kernel
theorem s3 : ∀ j : Fin 4, squared data j (3-j.val) := by decide +kernel
theorem denpos : ∀ h : Fin 41, 0 < data.inv 0 0 h := by decide +kernel
end Bohr135.Sector.Sector10to11
