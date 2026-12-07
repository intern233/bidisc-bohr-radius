import SchurWide09FGuardA
import SchurWide09FGuardB
import SchurWide09FGuardC
import SchurWide09FGuardCt
import SchurWide09FGuardXp
import SchurWide09FGuardXq
import SchurWide09FGuardRp
import SchurWide09FGuardRq
import SchurWide09FGuardYp
import SchurWide09FGuardYq
import SchurWide09FGuardQuad
import SchurWide09FGuardMid
import SchurWide09FGuardLoss
import SchurWide09FGuardComplement
import SchurWide09Binding
import SchurWide09FSolveP
import SchurWide09FSolveQ
import SchurWide09FQuad
import SchurWide09FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (9+3)) (rawP true 9) (rawQ true 9) (rawDiff true (z 9)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 9 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (9:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode09
