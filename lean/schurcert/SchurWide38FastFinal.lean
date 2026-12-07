import SchurWide38FGuardA
import SchurWide38FGuardB
import SchurWide38FGuardC
import SchurWide38FGuardCt
import SchurWide38FGuardXp
import SchurWide38FGuardXq
import SchurWide38FGuardRp
import SchurWide38FGuardRq
import SchurWide38FGuardYp
import SchurWide38FGuardYq
import SchurWide38FGuardQuad
import SchurWide38FGuardMid
import SchurWide38FGuardLoss
import SchurWide38FGuardComplement
import SchurWide38Binding
import SchurWide38FSolveP
import SchurWide38FSolveQ
import SchurWide38FQuad
import SchurWide38FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode38
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (38+3)) (rawP true 38) (rawQ true 38) (rawDiff true (z 38)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 38 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (38:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode38
