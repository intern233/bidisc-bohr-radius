import SchurWide48FGuardA
import SchurWide48FGuardB
import SchurWide48FGuardC
import SchurWide48FGuardCt
import SchurWide48FGuardXp
import SchurWide48FGuardXq
import SchurWide48FGuardRp
import SchurWide48FGuardRq
import SchurWide48FGuardYp
import SchurWide48FGuardYq
import SchurWide48FGuardQuad
import SchurWide48FGuardMid
import SchurWide48FGuardLoss
import SchurWide48FGuardComplement
import SchurWide48Binding
import SchurWide48FSolveP
import SchurWide48FSolveQ
import SchurWide48FQuad
import SchurWide48FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode48
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (48+3)) (rawP true 48) (rawQ true 48) (rawDiff true (z 48)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 48 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (48:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode48
