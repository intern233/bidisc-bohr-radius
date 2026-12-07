import SchurWide05FGuardA
import SchurWide05FGuardB
import SchurWide05FGuardC
import SchurWide05FGuardCt
import SchurWide05FGuardXp
import SchurWide05FGuardXq
import SchurWide05FGuardRp
import SchurWide05FGuardRq
import SchurWide05FGuardYp
import SchurWide05FGuardYq
import SchurWide05FGuardQuad
import SchurWide05FGuardMid
import SchurWide05FGuardLoss
import SchurWide05FGuardComplement
import SchurWide05Binding
import SchurWide05FSolveP
import SchurWide05FSolveQ
import SchurWide05FQuad
import SchurWide05FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode05
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (5+3)) (rawP true 5) (rawQ true 5) (rawDiff true (z 5)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 5 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (5:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode05
