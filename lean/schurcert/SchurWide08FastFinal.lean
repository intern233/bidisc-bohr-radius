import SchurWide08FGuardA
import SchurWide08FGuardB
import SchurWide08FGuardC
import SchurWide08FGuardCt
import SchurWide08FGuardXp
import SchurWide08FGuardXq
import SchurWide08FGuardRp
import SchurWide08FGuardRq
import SchurWide08FGuardYp
import SchurWide08FGuardYq
import SchurWide08FGuardQuad
import SchurWide08FGuardMid
import SchurWide08FGuardLoss
import SchurWide08FGuardComplement
import SchurWide08Binding
import SchurWide08FSolveP
import SchurWide08FSolveQ
import SchurWide08FQuad
import SchurWide08FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode08
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (8+3)) (rawP true 8) (rawQ true 8) (rawDiff true (z 8)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 8 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (8:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode08
