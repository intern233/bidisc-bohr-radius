import SchurWide03FGuardA
import SchurWide03FGuardB
import SchurWide03FGuardC
import SchurWide03FGuardCt
import SchurWide03FGuardXp
import SchurWide03FGuardXq
import SchurWide03FGuardRp
import SchurWide03FGuardRq
import SchurWide03FGuardYp
import SchurWide03FGuardYq
import SchurWide03FGuardQuad
import SchurWide03FGuardMid
import SchurWide03FGuardLoss
import SchurWide03FGuardComplement
import SchurWide03Binding
import SchurWide03FSolveP
import SchurWide03FSolveQ
import SchurWide03FQuad
import SchurWide03FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode03
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (3+3)) (rawP true 3) (rawQ true 3) (rawDiff true (z 3)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 3 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (3:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode03
