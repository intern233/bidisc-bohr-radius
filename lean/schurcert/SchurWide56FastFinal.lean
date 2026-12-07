import SchurWide56FGuardA
import SchurWide56FGuardB
import SchurWide56FGuardC
import SchurWide56FGuardCt
import SchurWide56FGuardXp
import SchurWide56FGuardXq
import SchurWide56FGuardRp
import SchurWide56FGuardRq
import SchurWide56FGuardYp
import SchurWide56FGuardYq
import SchurWide56FGuardQuad
import SchurWide56FGuardMid
import SchurWide56FGuardLoss
import SchurWide56FGuardComplement
import SchurWide56Binding
import SchurWide56FSolveP
import SchurWide56FSolveQ
import SchurWide56FQuad
import SchurWide56FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode56
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (56+3)) (rawP true 56) (rawQ true 56) (rawDiff true (z 56)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 56 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (56:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode56
