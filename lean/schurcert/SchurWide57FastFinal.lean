import SchurWide57FGuardA
import SchurWide57FGuardB
import SchurWide57FGuardC
import SchurWide57FGuardCt
import SchurWide57FGuardXp
import SchurWide57FGuardXq
import SchurWide57FGuardRp
import SchurWide57FGuardRq
import SchurWide57FGuardYp
import SchurWide57FGuardYq
import SchurWide57FGuardQuad
import SchurWide57FGuardMid
import SchurWide57FGuardLoss
import SchurWide57FGuardComplement
import SchurWide57Binding
import SchurWide57FSolveP
import SchurWide57FSolveQ
import SchurWide57FQuad
import SchurWide57FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode57
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (57+3)) (rawP true 57) (rawQ true 57) (rawDiff true (z 57)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 57 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (57:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode57
