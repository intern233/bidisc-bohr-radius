import SchurWide02FGuardA
import SchurWide02FGuardB
import SchurWide02FGuardC
import SchurWide02FGuardCt
import SchurWide02FGuardXp
import SchurWide02FGuardXq
import SchurWide02FGuardRp
import SchurWide02FGuardRq
import SchurWide02FGuardYp
import SchurWide02FGuardYq
import SchurWide02FGuardQuad
import SchurWide02FGuardMid
import SchurWide02FGuardLoss
import SchurWide02FGuardComplement
import SchurWide02Binding
import SchurWide02FSolveP
import SchurWide02FSolveQ
import SchurWide02FQuad
import SchurWide02FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode02
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (2+3)) (rawP true 2) (rawQ true 2) (rawDiff true (z 2)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 2 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (2:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode02
