import SchurWide10FGuardA
import SchurWide10FGuardB
import SchurWide10FGuardC
import SchurWide10FGuardCt
import SchurWide10FGuardXp
import SchurWide10FGuardXq
import SchurWide10FGuardRp
import SchurWide10FGuardRq
import SchurWide10FGuardYp
import SchurWide10FGuardYq
import SchurWide10FGuardQuad
import SchurWide10FGuardMid
import SchurWide10FGuardLoss
import SchurWide10FGuardComplement
import SchurWide10Binding
import SchurWide10FSolveP
import SchurWide10FSolveQ
import SchurWide10FQuad
import SchurWide10FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode10
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (10+3)) (rawP true 10) (rawQ true 10) (rawDiff true (z 10)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 10 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (10:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode10
