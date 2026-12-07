import SchurWide35FGuardA
import SchurWide35FGuardB
import SchurWide35FGuardC
import SchurWide35FGuardCt
import SchurWide35FGuardXp
import SchurWide35FGuardXq
import SchurWide35FGuardRp
import SchurWide35FGuardRq
import SchurWide35FGuardYp
import SchurWide35FGuardYq
import SchurWide35FGuardQuad
import SchurWide35FGuardMid
import SchurWide35FGuardLoss
import SchurWide35FGuardComplement
import SchurWide35Binding
import SchurWide35FSolveP
import SchurWide35FSolveQ
import SchurWide35FQuad
import SchurWide35FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode35
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (35+3)) (rawP true 35) (rawQ true 35) (rawDiff true (z 35)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 35 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (35:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode35
