import SchurWide59FGuardA
import SchurWide59FGuardB
import SchurWide59FGuardC
import SchurWide59FGuardCt
import SchurWide59FGuardXp
import SchurWide59FGuardXq
import SchurWide59FGuardRp
import SchurWide59FGuardRq
import SchurWide59FGuardYp
import SchurWide59FGuardYq
import SchurWide59FGuardQuad
import SchurWide59FGuardMid
import SchurWide59FGuardLoss
import SchurWide59FGuardComplement
import SchurWide59Binding
import SchurWide59FSolveP
import SchurWide59FSolveQ
import SchurWide59FQuad
import SchurWide59FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode59
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (59+3)) (rawP true 59) (rawQ true 59) (rawDiff true (z 59)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 59 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (59:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode59
