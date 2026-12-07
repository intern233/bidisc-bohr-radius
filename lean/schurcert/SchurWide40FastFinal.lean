import SchurWide40FGuardA
import SchurWide40FGuardB
import SchurWide40FGuardC
import SchurWide40FGuardCt
import SchurWide40FGuardXp
import SchurWide40FGuardXq
import SchurWide40FGuardRp
import SchurWide40FGuardRq
import SchurWide40FGuardYp
import SchurWide40FGuardYq
import SchurWide40FGuardQuad
import SchurWide40FGuardMid
import SchurWide40FGuardLoss
import SchurWide40FGuardComplement
import SchurWide40Binding
import SchurWide40FSolveP
import SchurWide40FSolveQ
import SchurWide40FQuad
import SchurWide40FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode40
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (40+3)) (rawP true 40) (rawQ true 40) (rawDiff true (z 40)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 40 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (40:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode40
