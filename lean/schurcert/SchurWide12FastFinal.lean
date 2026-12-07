import SchurWide12FGuardA
import SchurWide12FGuardB
import SchurWide12FGuardC
import SchurWide12FGuardCt
import SchurWide12FGuardXp
import SchurWide12FGuardXq
import SchurWide12FGuardRp
import SchurWide12FGuardRq
import SchurWide12FGuardYp
import SchurWide12FGuardYq
import SchurWide12FGuardQuad
import SchurWide12FGuardMid
import SchurWide12FGuardLoss
import SchurWide12FGuardComplement
import SchurWide12Binding
import SchurWide12FSolveP
import SchurWide12FSolveQ
import SchurWide12FQuad
import SchurWide12FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode12
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (12+3)) (rawP true 12) (rawQ true 12) (rawDiff true (z 12)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 12 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (12:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode12
