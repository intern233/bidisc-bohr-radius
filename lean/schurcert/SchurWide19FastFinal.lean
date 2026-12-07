import SchurWide19FGuardA
import SchurWide19FGuardB
import SchurWide19FGuardC
import SchurWide19FGuardCt
import SchurWide19FGuardXp
import SchurWide19FGuardXq
import SchurWide19FGuardRp
import SchurWide19FGuardRq
import SchurWide19FGuardYp
import SchurWide19FGuardYq
import SchurWide19FGuardQuad
import SchurWide19FGuardMid
import SchurWide19FGuardLoss
import SchurWide19FGuardComplement
import SchurWide19Binding
import SchurWide19FSolveP
import SchurWide19FSolveQ
import SchurWide19FQuad
import SchurWide19FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode19
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (19+3)) (rawP true 19) (rawQ true 19) (rawDiff true (z 19)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 19 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (19:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode19
