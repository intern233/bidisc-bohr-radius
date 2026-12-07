import SchurWide41FGuardA
import SchurWide41FGuardB
import SchurWide41FGuardC
import SchurWide41FGuardCt
import SchurWide41FGuardXp
import SchurWide41FGuardXq
import SchurWide41FGuardRp
import SchurWide41FGuardRq
import SchurWide41FGuardYp
import SchurWide41FGuardYq
import SchurWide41FGuardQuad
import SchurWide41FGuardMid
import SchurWide41FGuardLoss
import SchurWide41FGuardComplement
import SchurWide41Binding
import SchurWide41FSolveP
import SchurWide41FSolveQ
import SchurWide41FQuad
import SchurWide41FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode41
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (41+3)) (rawP true 41) (rawQ true 41) (rawDiff true (z 41)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 41 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (41:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode41
