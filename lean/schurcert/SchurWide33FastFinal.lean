import SchurWide33FGuardA
import SchurWide33FGuardB
import SchurWide33FGuardC
import SchurWide33FGuardCt
import SchurWide33FGuardXp
import SchurWide33FGuardXq
import SchurWide33FGuardRp
import SchurWide33FGuardRq
import SchurWide33FGuardYp
import SchurWide33FGuardYq
import SchurWide33FGuardQuad
import SchurWide33FGuardMid
import SchurWide33FGuardLoss
import SchurWide33FGuardComplement
import SchurWide33Binding
import SchurWide33FSolveP
import SchurWide33FSolveQ
import SchurWide33FQuad
import SchurWide33FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode33
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (33+3)) (rawP true 33) (rawQ true 33) (rawDiff true (z 33)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 33 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (33:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode33
