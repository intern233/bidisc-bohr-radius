import Sector10to11Data
namespace Bohr135.Sector.Sector10to11
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem r12 : ∀ j : Fin 13, recurrence 10 11 data j (12-j.val) := by decide +kernel
theorem s12 : ∀ j : Fin 13, squared data j (12-j.val) := by decide +kernel
theorem r13 : ∀ j : Fin 14, recurrence 10 11 data j (13-j.val) := by decide +kernel
theorem s13 : ∀ j : Fin 14, squared data j (13-j.val) := by decide +kernel
theorem r14 : ∀ j : Fin 15, recurrence 10 11 data j (14-j.val) := by decide +kernel
theorem s14 : ∀ j : Fin 15, squared data j (14-j.val) := by decide +kernel
theorem r15 : ∀ j : Fin 16, recurrence 10 11 data j (15-j.val) := by decide +kernel
theorem s15 : ∀ j : Fin 16, squared data j (15-j.val) := by decide +kernel
end Bohr135.Sector.Sector10to11
