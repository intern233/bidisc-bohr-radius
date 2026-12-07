import SchurWide28FGuardA
import SchurWide28FGuardB
import SchurWide28FGuardC
import SchurWide28FGuardCt
import SchurWide28FGuardXp
import SchurWide28FGuardXq
import SchurWide28FGuardRp
import SchurWide28FGuardRq
import SchurWide28FGuardYp
import SchurWide28FGuardYq
import SchurWide28FGuardQuad
import SchurWide28FGuardMid
import SchurWide28FGuardLoss
import SchurWide28FGuardComplement
import SchurWide28Binding
import SchurWide28FSolveP
import SchurWide28FSolveQ
import SchurWide28FQuad
import SchurWide28FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode28
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (28+3)) (rawP true 28) (rawQ true 28) (rawDiff true (z 28)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 28 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (28:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode28
