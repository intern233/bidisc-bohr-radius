import SchurWide26FGuardA
import SchurWide26FGuardB
import SchurWide26FGuardC
import SchurWide26FGuardCt
import SchurWide26FGuardXp
import SchurWide26FGuardXq
import SchurWide26FGuardRp
import SchurWide26FGuardRq
import SchurWide26FGuardYp
import SchurWide26FGuardYq
import SchurWide26FGuardQuad
import SchurWide26FGuardMid
import SchurWide26FGuardLoss
import SchurWide26FGuardComplement
import SchurWide26Binding
import SchurWide26FSolveP
import SchurWide26FSolveQ
import SchurWide26FQuad
import SchurWide26FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode26
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (26+3)) (rawP true 26) (rawQ true 26) (rawDiff true (z 26)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 26 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (26:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode26
