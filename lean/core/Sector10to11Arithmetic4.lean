import Sector10to11Data
namespace Bohr135.Sector.Sector10to11
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem r16 : ∀ j : Fin 17, recurrence 10 11 data j (16-j.val) := by decide +kernel
theorem s16 : ∀ j : Fin 17, squared data j (16-j.val) := by decide +kernel
theorem r17 : ∀ j : Fin 18, recurrence 10 11 data j (17-j.val) := by decide +kernel
theorem s17 : ∀ j : Fin 18, squared data j (17-j.val) := by decide +kernel
theorem r18 : ∀ j : Fin 19, recurrence 10 11 data j (18-j.val) := by decide +kernel
theorem s18 : ∀ j : Fin 19, squared data j (18-j.val) := by decide +kernel
theorem r19 : ∀ j : Fin 20, recurrence 10 11 data j (19-j.val) := by decide +kernel
theorem s19 : ∀ j : Fin 20, squared data j (19-j.val) := by decide +kernel
end Bohr135.Sector.Sector10to11
