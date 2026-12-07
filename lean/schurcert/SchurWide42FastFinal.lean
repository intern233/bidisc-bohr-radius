import SchurWide42FGuardA
import SchurWide42FGuardB
import SchurWide42FGuardC
import SchurWide42FGuardCt
import SchurWide42FGuardXp
import SchurWide42FGuardXq
import SchurWide42FGuardRp
import SchurWide42FGuardRq
import SchurWide42FGuardYp
import SchurWide42FGuardYq
import SchurWide42FGuardQuad
import SchurWide42FGuardMid
import SchurWide42FGuardLoss
import SchurWide42FGuardComplement
import SchurWide42Binding
import SchurWide42FSolveP
import SchurWide42FSolveQ
import SchurWide42FQuad
import SchurWide42FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode42
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (42+3)) (rawP true 42) (rawQ true 42) (rawDiff true (z 42)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 42 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (42:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode42
