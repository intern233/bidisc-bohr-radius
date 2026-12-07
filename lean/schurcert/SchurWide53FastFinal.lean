import SchurWide53FGuardA
import SchurWide53FGuardB
import SchurWide53FGuardC
import SchurWide53FGuardCt
import SchurWide53FGuardXp
import SchurWide53FGuardXq
import SchurWide53FGuardRp
import SchurWide53FGuardRq
import SchurWide53FGuardYp
import SchurWide53FGuardYq
import SchurWide53FGuardQuad
import SchurWide53FGuardMid
import SchurWide53FGuardLoss
import SchurWide53FGuardComplement
import SchurWide53Binding
import SchurWide53FSolveP
import SchurWide53FSolveQ
import SchurWide53FQuad
import SchurWide53FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode53
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (53+3)) (rawP true 53) (rawQ true 53) (rawDiff true (z 53)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 53 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (53:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode53
