import SchurWide22FGuardA
import SchurWide22FGuardB
import SchurWide22FGuardC
import SchurWide22FGuardCt
import SchurWide22FGuardXp
import SchurWide22FGuardXq
import SchurWide22FGuardRp
import SchurWide22FGuardRq
import SchurWide22FGuardYp
import SchurWide22FGuardYq
import SchurWide22FGuardQuad
import SchurWide22FGuardMid
import SchurWide22FGuardLoss
import SchurWide22FGuardComplement
import SchurWide22Binding
import SchurWide22FSolveP
import SchurWide22FSolveQ
import SchurWide22FQuad
import SchurWide22FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode22
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (22+3)) (rawP true 22) (rawQ true 22) (rawDiff true (z 22)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 22 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (22:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode22
