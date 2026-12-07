import SchurWide52FGuardA
import SchurWide52FGuardB
import SchurWide52FGuardC
import SchurWide52FGuardCt
import SchurWide52FGuardXp
import SchurWide52FGuardXq
import SchurWide52FGuardRp
import SchurWide52FGuardRq
import SchurWide52FGuardYp
import SchurWide52FGuardYq
import SchurWide52FGuardQuad
import SchurWide52FGuardMid
import SchurWide52FGuardLoss
import SchurWide52FGuardComplement
import SchurWide52Binding
import SchurWide52FSolveP
import SchurWide52FSolveQ
import SchurWide52FQuad
import SchurWide52FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode52
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (52+3)) (rawP true 52) (rawQ true 52) (rawDiff true (z 52)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 52 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (52:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode52
