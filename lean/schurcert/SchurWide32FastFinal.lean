import SchurWide32FGuardA
import SchurWide32FGuardB
import SchurWide32FGuardC
import SchurWide32FGuardCt
import SchurWide32FGuardXp
import SchurWide32FGuardXq
import SchurWide32FGuardRp
import SchurWide32FGuardRq
import SchurWide32FGuardYp
import SchurWide32FGuardYq
import SchurWide32FGuardQuad
import SchurWide32FGuardMid
import SchurWide32FGuardLoss
import SchurWide32FGuardComplement
import SchurWide32Binding
import SchurWide32FSolveP
import SchurWide32FSolveQ
import SchurWide32FQuad
import SchurWide32FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode32
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (32+3)) (rawP true 32) (rawQ true 32) (rawDiff true (z 32)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 32 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (32:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode32
