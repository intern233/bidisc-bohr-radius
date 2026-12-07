import Sector16to32Data
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Bohr135.Sector.Sector16to32
theorem r10 : ∀ j : Fin 11, recurrence 16 32 data j (10-j.val) := by decide +kernel
theorem s10 : ∀ j : Fin 11, squared data j (10-j.val) := by decide +kernel
theorem r11 : ∀ j : Fin 12, recurrence 16 32 data j (11-j.val) := by decide +kernel
theorem s11 : ∀ j : Fin 12, squared data j (11-j.val) := by decide +kernel
theorem r12 : ∀ j : Fin 13, recurrence 16 32 data j (12-j.val) := by decide +kernel
theorem s12 : ∀ j : Fin 13, squared data j (12-j.val) := by decide +kernel
theorem r13 : ∀ j : Fin 14, recurrence 16 32 data j (13-j.val) := by decide +kernel
theorem s13 : ∀ j : Fin 14, squared data j (13-j.val) := by decide +kernel
theorem r14 : ∀ j : Fin 15, recurrence 16 32 data j (14-j.val) := by decide +kernel
theorem s14 : ∀ j : Fin 15, squared data j (14-j.val) := by decide +kernel
theorem r15 : ∀ j : Fin 16, recurrence 16 32 data j (15-j.val) := by decide +kernel
theorem s15 : ∀ j : Fin 16, squared data j (15-j.val) := by decide +kernel
end Bohr135.Sector.Sector16to32
