import SchurWide62FGuardA
import SchurWide62FGuardB
import SchurWide62FGuardC
import SchurWide62FGuardCt
import SchurWide62FGuardXp
import SchurWide62FGuardXq
import SchurWide62FGuardRp
import SchurWide62FGuardRq
import SchurWide62FGuardYp
import SchurWide62FGuardYq
import SchurWide62FGuardQuad
import SchurWide62FGuardMid
import SchurWide62FGuardLoss
import SchurWide62FGuardComplement
import SchurWide62Binding
import SchurWide62FSolveP
import SchurWide62FSolveQ
import SchurWide62FQuad
import SchurWide62FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode62
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (62+3)) (rawP true 62) (rawQ true 62) (rawDiff true (z 62)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 62 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (62:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode62
