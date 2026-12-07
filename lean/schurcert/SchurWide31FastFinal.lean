import SchurWide31FGuardA
import SchurWide31FGuardB
import SchurWide31FGuardC
import SchurWide31FGuardCt
import SchurWide31FGuardXp
import SchurWide31FGuardXq
import SchurWide31FGuardRp
import SchurWide31FGuardRq
import SchurWide31FGuardYp
import SchurWide31FGuardYq
import SchurWide31FGuardQuad
import SchurWide31FGuardMid
import SchurWide31FGuardLoss
import SchurWide31FGuardComplement
import SchurWide31Binding
import SchurWide31FSolveP
import SchurWide31FSolveQ
import SchurWide31FQuad
import SchurWide31FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode31
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (31+3)) (rawP true 31) (rawQ true 31) (rawDiff true (z 31)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 31 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (31:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode31
