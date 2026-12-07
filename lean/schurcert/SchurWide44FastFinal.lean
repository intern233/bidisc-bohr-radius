import SchurWide44FGuardA
import SchurWide44FGuardB
import SchurWide44FGuardC
import SchurWide44FGuardCt
import SchurWide44FGuardXp
import SchurWide44FGuardXq
import SchurWide44FGuardRp
import SchurWide44FGuardRq
import SchurWide44FGuardYp
import SchurWide44FGuardYq
import SchurWide44FGuardQuad
import SchurWide44FGuardMid
import SchurWide44FGuardLoss
import SchurWide44FGuardComplement
import SchurWide44Binding
import SchurWide44FSolveP
import SchurWide44FSolveQ
import SchurWide44FQuad
import SchurWide44FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode44
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (44+3)) (rawP true 44) (rawQ true 44) (rawDiff true (z 44)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 44 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (44:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode44
