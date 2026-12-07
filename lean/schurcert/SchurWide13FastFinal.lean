import SchurWide13FGuardA
import SchurWide13FGuardB
import SchurWide13FGuardC
import SchurWide13FGuardCt
import SchurWide13FGuardXp
import SchurWide13FGuardXq
import SchurWide13FGuardRp
import SchurWide13FGuardRq
import SchurWide13FGuardYp
import SchurWide13FGuardYq
import SchurWide13FGuardQuad
import SchurWide13FGuardMid
import SchurWide13FGuardLoss
import SchurWide13FGuardComplement
import SchurWide13Binding
import SchurWide13FSolveP
import SchurWide13FSolveQ
import SchurWide13FQuad
import SchurWide13FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode13
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (13+3)) (rawP true 13) (rawQ true 13) (rawDiff true (z 13)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 13 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (13:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode13
