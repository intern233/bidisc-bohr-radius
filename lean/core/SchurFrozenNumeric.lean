import SchurMidJoined
import SchurFrozenBridge
open Matrix Bidisc.CoeffGram BidiscBohr.Certificate.Frozen
noncomputable section
namespace BidiscBohr.SchurCert

theorem checked_frozen_schur
    (h : ∀ k : Fin 63,∃ w : RowPacket,
      ModeFacts (degree (k.val+3)) (rawP true k) (rawQ true k) (rawDiff true (z k)) w ∧
      ∀ i j : Fin 66,w.mid i j=mids k i j) :
    (∀ k : Fin 7,∀ i j, ‖(trueB ⟨k.val,by omega⟩-frozenB k) i j‖<1/(2:ℝ)^50) ∧
    (∀ i j, ‖(trueM-frozenM) i j‖<1/(2:ℝ)^50) :=
  frozen_schur_enclosures h active_row_checked base_row_checked

theorem checked_midpoint_M :
    ∀ i j : Fin 66,‖(shiftDual (J true) matrixBase-(∑ k,midM k)-frozenM) i j‖≤3/(4*(2:ℝ)^50) :=
  fun i j => midpoint_M_row i j (base_row_checked i)

theorem checked_midpoint_B :
    ∀ k : Fin 7,∀ i j : Fin 66,‖(midM ⟨k.val,by omega⟩-frozenB k) i j‖≤3/(4*(2:ℝ)^50) :=
  fun k i j => midpoint_B_row k i j (active_row_checked k i)
#print axioms checked_frozen_schur
#print axioms checked_midpoint_M
#print axioms checked_midpoint_B
end BidiscBohr.SchurCert
