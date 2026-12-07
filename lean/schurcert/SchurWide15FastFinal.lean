import SchurWide15FGuardA
import SchurWide15FGuardB
import SchurWide15FGuardC
import SchurWide15FGuardCt
import SchurWide15FGuardXp
import SchurWide15FGuardXq
import SchurWide15FGuardRp
import SchurWide15FGuardRq
import SchurWide15FGuardYp
import SchurWide15FGuardYq
import SchurWide15FGuardQuad
import SchurWide15FGuardMid
import SchurWide15FGuardLoss
import SchurWide15FGuardComplement
import SchurWide15Binding
import SchurWide15FSolveP
import SchurWide15FSolveQ
import SchurWide15FQuad
import SchurWide15FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode15
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (15+3)) (rawP true 15) (rawQ true 15) (rawDiff true (z 15)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 15 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (15:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode15
