import SchurWide36FGuardA
import SchurWide36FGuardB
import SchurWide36FGuardC
import SchurWide36FGuardCt
import SchurWide36FGuardXp
import SchurWide36FGuardXq
import SchurWide36FGuardRp
import SchurWide36FGuardRq
import SchurWide36FGuardYp
import SchurWide36FGuardYq
import SchurWide36FGuardQuad
import SchurWide36FGuardMid
import SchurWide36FGuardLoss
import SchurWide36FGuardComplement
import SchurWide36Binding
import SchurWide36FSolveP
import SchurWide36FSolveQ
import SchurWide36FQuad
import SchurWide36FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode36
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (36+3)) (rawP true 36) (rawQ true 36) (rawDiff true (z 36)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 36 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (36:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode36
