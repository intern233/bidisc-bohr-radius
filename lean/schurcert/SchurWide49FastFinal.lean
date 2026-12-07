import SchurWide49FGuardA
import SchurWide49FGuardB
import SchurWide49FGuardC
import SchurWide49FGuardCt
import SchurWide49FGuardXp
import SchurWide49FGuardXq
import SchurWide49FGuardRp
import SchurWide49FGuardRq
import SchurWide49FGuardYp
import SchurWide49FGuardYq
import SchurWide49FGuardQuad
import SchurWide49FGuardMid
import SchurWide49FGuardLoss
import SchurWide49FGuardComplement
import SchurWide49Binding
import SchurWide49FSolveP
import SchurWide49FSolveQ
import SchurWide49FQuad
import SchurWide49FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode49
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (49+3)) (rawP true 49) (rawQ true 49) (rawDiff true (z 49)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 49 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (49:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode49
