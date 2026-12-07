import SchurWide18FGuardA
import SchurWide18FGuardB
import SchurWide18FGuardC
import SchurWide18FGuardCt
import SchurWide18FGuardXp
import SchurWide18FGuardXq
import SchurWide18FGuardRp
import SchurWide18FGuardRq
import SchurWide18FGuardYp
import SchurWide18FGuardYq
import SchurWide18FGuardQuad
import SchurWide18FGuardMid
import SchurWide18FGuardLoss
import SchurWide18FGuardComplement
import SchurWide18Binding
import SchurWide18FSolveP
import SchurWide18FSolveQ
import SchurWide18FQuad
import SchurWide18FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode18
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (18+3)) (rawP true 18) (rawQ true 18) (rawDiff true (z 18)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 18 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (18:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode18
