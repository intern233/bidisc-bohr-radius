import SchurWide55FGuardA
import SchurWide55FGuardB
import SchurWide55FGuardC
import SchurWide55FGuardCt
import SchurWide55FGuardXp
import SchurWide55FGuardXq
import SchurWide55FGuardRp
import SchurWide55FGuardRq
import SchurWide55FGuardYp
import SchurWide55FGuardYq
import SchurWide55FGuardQuad
import SchurWide55FGuardMid
import SchurWide55FGuardLoss
import SchurWide55FGuardComplement
import SchurWide55Binding
import SchurWide55FSolveP
import SchurWide55FSolveQ
import SchurWide55FQuad
import SchurWide55FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode55
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (55+3)) (rawP true 55) (rawQ true 55) (rawDiff true (z 55)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 55 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (55:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode55
