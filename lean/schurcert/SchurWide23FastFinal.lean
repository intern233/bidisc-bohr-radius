import SchurWide23FGuardA
import SchurWide23FGuardB
import SchurWide23FGuardC
import SchurWide23FGuardCt
import SchurWide23FGuardXp
import SchurWide23FGuardXq
import SchurWide23FGuardRp
import SchurWide23FGuardRq
import SchurWide23FGuardYp
import SchurWide23FGuardYq
import SchurWide23FGuardQuad
import SchurWide23FGuardMid
import SchurWide23FGuardLoss
import SchurWide23FGuardComplement
import SchurWide23Binding
import SchurWide23FSolveP
import SchurWide23FSolveQ
import SchurWide23FQuad
import SchurWide23FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode23
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (23+3)) (rawP true 23) (rawQ true 23) (rawDiff true (z 23)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 23 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (23:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode23
