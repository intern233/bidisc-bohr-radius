import SchurWide25FGuardA
import SchurWide25FGuardB
import SchurWide25FGuardC
import SchurWide25FGuardCt
import SchurWide25FGuardXp
import SchurWide25FGuardXq
import SchurWide25FGuardRp
import SchurWide25FGuardRq
import SchurWide25FGuardYp
import SchurWide25FGuardYq
import SchurWide25FGuardQuad
import SchurWide25FGuardMid
import SchurWide25FGuardLoss
import SchurWide25FGuardComplement
import SchurWide25Binding
import SchurWide25FSolveP
import SchurWide25FSolveQ
import SchurWide25FQuad
import SchurWide25FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode25
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (25+3)) (rawP true 25) (rawQ true 25) (rawDiff true (z 25)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 25 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (25:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode25
