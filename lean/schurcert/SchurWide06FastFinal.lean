import SchurWide06FGuardA
import SchurWide06FGuardB
import SchurWide06FGuardC
import SchurWide06FGuardCt
import SchurWide06FGuardXp
import SchurWide06FGuardXq
import SchurWide06FGuardRp
import SchurWide06FGuardRq
import SchurWide06FGuardYp
import SchurWide06FGuardYq
import SchurWide06FGuardQuad
import SchurWide06FGuardMid
import SchurWide06FGuardLoss
import SchurWide06FGuardComplement
import SchurWide06Binding
import SchurWide06FSolveP
import SchurWide06FSolveQ
import SchurWide06FQuad
import SchurWide06FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode06
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (6+3)) (rawP true 6) (rawQ true 6) (rawDiff true (z 6)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 6 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (6:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode06
