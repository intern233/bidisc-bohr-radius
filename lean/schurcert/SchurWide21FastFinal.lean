import SchurWide21FGuardA
import SchurWide21FGuardB
import SchurWide21FGuardC
import SchurWide21FGuardCt
import SchurWide21FGuardXp
import SchurWide21FGuardXq
import SchurWide21FGuardRp
import SchurWide21FGuardRq
import SchurWide21FGuardYp
import SchurWide21FGuardYq
import SchurWide21FGuardQuad
import SchurWide21FGuardMid
import SchurWide21FGuardLoss
import SchurWide21FGuardComplement
import SchurWide21Binding
import SchurWide21FSolveP
import SchurWide21FSolveQ
import SchurWide21FQuad
import SchurWide21FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode21
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (21+3)) (rawP true 21) (rawQ true 21) (rawDiff true (z 21)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 21 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (21:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode21
