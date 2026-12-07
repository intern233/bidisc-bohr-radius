import SchurWide60FGuardA
import SchurWide60FGuardB
import SchurWide60FGuardC
import SchurWide60FGuardCt
import SchurWide60FGuardXp
import SchurWide60FGuardXq
import SchurWide60FGuardRp
import SchurWide60FGuardRq
import SchurWide60FGuardYp
import SchurWide60FGuardYq
import SchurWide60FGuardQuad
import SchurWide60FGuardMid
import SchurWide60FGuardLoss
import SchurWide60FGuardComplement
import SchurWide60Binding
import SchurWide60FSolveP
import SchurWide60FSolveQ
import SchurWide60FQuad
import SchurWide60FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode60
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (60+3)) (rawP true 60) (rawQ true 60) (rawDiff true (z 60)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 60 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (60:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode60
