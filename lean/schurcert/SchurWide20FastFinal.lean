import SchurWide20FGuardA
import SchurWide20FGuardB
import SchurWide20FGuardC
import SchurWide20FGuardCt
import SchurWide20FGuardXp
import SchurWide20FGuardXq
import SchurWide20FGuardRp
import SchurWide20FGuardRq
import SchurWide20FGuardYp
import SchurWide20FGuardYq
import SchurWide20FGuardQuad
import SchurWide20FGuardMid
import SchurWide20FGuardLoss
import SchurWide20FGuardComplement
import SchurWide20Binding
import SchurWide20FSolveP
import SchurWide20FSolveQ
import SchurWide20FQuad
import SchurWide20FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode20
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (20+3)) (rawP true 20) (rawQ true 20) (rawDiff true (z 20)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 20 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (20:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode20
