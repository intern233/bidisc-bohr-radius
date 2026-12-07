import SchurWide16FGuardA
import SchurWide16FGuardB
import SchurWide16FGuardC
import SchurWide16FGuardCt
import SchurWide16FGuardXp
import SchurWide16FGuardXq
import SchurWide16FGuardRp
import SchurWide16FGuardRq
import SchurWide16FGuardYp
import SchurWide16FGuardYq
import SchurWide16FGuardQuad
import SchurWide16FGuardMid
import SchurWide16FGuardLoss
import SchurWide16FGuardComplement
import SchurWide16Binding
import SchurWide16FSolveP
import SchurWide16FSolveQ
import SchurWide16FQuad
import SchurWide16FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode16
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (16+3)) (rawP true 16) (rawQ true 16) (rawDiff true (z 16)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 16 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (16:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode16
