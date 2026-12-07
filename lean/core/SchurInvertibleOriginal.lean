import SchurFrozenBridge
open Matrix Bidisc.CoeffGram BidiscBohr.Certificate.Frozen
noncomputable section
namespace BidiscBohr.SchurCert

theorem original_det_units (k : Fin 63) (w : RowPacket)
    (F : ModeFacts (degree (k.val + 3)) (rawP true k) (rawQ true k) (rawDiff true (z k)) w) :
    IsUnit (matrixP true k).det ∧ IsUnit (matrixQ true k).det := by
  obtain ⟨hX, hY, hP, hQ, _⟩ := bounds_transport F
  rw [trueP_scale, trueQ_scale]
  exact ⟨(inverse_posterior _ _ hX hP).1, (inverse_posterior _ _ hY hQ).1⟩

end BidiscBohr.SchurCert
