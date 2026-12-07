import SchurWide07FGuardA
import SchurWide07FGuardB
import SchurWide07FGuardC
import SchurWide07FGuardCt
import SchurWide07FGuardXp
import SchurWide07FGuardXq
import SchurWide07FGuardRp
import SchurWide07FGuardRq
import SchurWide07FGuardYp
import SchurWide07FGuardYq
import SchurWide07FGuardQuad
import SchurWide07FGuardMid
import SchurWide07FGuardLoss
import SchurWide07FGuardComplement
import SchurWide07Binding
import SchurWide07FSolveP
import SchurWide07FSolveQ
import SchurWide07FQuad
import SchurWide07FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode07
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (7+3)) (rawP true 7) (rawQ true 7) (rawDiff true (z 7)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 7 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (7:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode07
