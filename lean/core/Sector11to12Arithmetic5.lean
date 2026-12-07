import Sector11to12Data
namespace Bohr135.Sector.Sector11to12
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem r20 : ∀ j : Fin 21, recurrence 11 12 data j (20-j.val) := by decide +kernel
theorem s20 : ∀ j : Fin 21, squared data j (20-j.val) := by decide +kernel
end Bohr135.Sector.Sector11to12
