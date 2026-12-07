import SchurWide61FGuardA
import SchurWide61FGuardB
import SchurWide61FGuardC
import SchurWide61FGuardCt
import SchurWide61FGuardXp
import SchurWide61FGuardXq
import SchurWide61FGuardRp
import SchurWide61FGuardRq
import SchurWide61FGuardYp
import SchurWide61FGuardYq
import SchurWide61FGuardQuad
import SchurWide61FGuardMid
import SchurWide61FGuardLoss
import SchurWide61FGuardComplement
import SchurWide61Binding
import SchurWide61FSolveP
import SchurWide61FSolveQ
import SchurWide61FQuad
import SchurWide61FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode61
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (61+3)) (rawP true 61) (rawQ true 61) (rawDiff true (z 61)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 61 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (61:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode61
