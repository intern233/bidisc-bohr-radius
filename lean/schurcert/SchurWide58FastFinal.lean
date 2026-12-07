import SchurWide58FGuardA
import SchurWide58FGuardB
import SchurWide58FGuardC
import SchurWide58FGuardCt
import SchurWide58FGuardXp
import SchurWide58FGuardXq
import SchurWide58FGuardRp
import SchurWide58FGuardRq
import SchurWide58FGuardYp
import SchurWide58FGuardYq
import SchurWide58FGuardQuad
import SchurWide58FGuardMid
import SchurWide58FGuardLoss
import SchurWide58FGuardComplement
import SchurWide58Binding
import SchurWide58FSolveP
import SchurWide58FSolveQ
import SchurWide58FQuad
import SchurWide58FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode58
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (58+3)) (rawP true 58) (rawQ true 58) (rawDiff true (z 58)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 58 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (58:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode58
