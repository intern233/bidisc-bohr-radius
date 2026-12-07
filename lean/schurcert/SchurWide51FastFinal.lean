import SchurWide51FGuardA
import SchurWide51FGuardB
import SchurWide51FGuardC
import SchurWide51FGuardCt
import SchurWide51FGuardXp
import SchurWide51FGuardXq
import SchurWide51FGuardRp
import SchurWide51FGuardRq
import SchurWide51FGuardYp
import SchurWide51FGuardYq
import SchurWide51FGuardQuad
import SchurWide51FGuardMid
import SchurWide51FGuardLoss
import SchurWide51FGuardComplement
import SchurWide51Binding
import SchurWide51FSolveP
import SchurWide51FSolveQ
import SchurWide51FQuad
import SchurWide51FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode51
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (51+3)) (rawP true 51) (rawQ true 51) (rawDiff true (z 51)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 51 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (51:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode51
