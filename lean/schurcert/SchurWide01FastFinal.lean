import SchurWide01FGuardA
import SchurWide01FGuardB
import SchurWide01FGuardC
import SchurWide01FGuardCt
import SchurWide01FGuardXp
import SchurWide01FGuardXq
import SchurWide01FGuardRp
import SchurWide01FGuardRq
import SchurWide01FGuardYp
import SchurWide01FGuardYq
import SchurWide01FGuardQuad
import SchurWide01FGuardMid
import SchurWide01FGuardLoss
import SchurWide01FGuardComplement
import SchurWide01Binding
import SchurWide01FSolveP
import SchurWide01FSolveQ
import SchurWide01FQuad
import SchurWide01FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode01
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (1+3)) (rawP true 1) (rawQ true 1) (rawDiff true (z 1)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 1 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (1:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode01
