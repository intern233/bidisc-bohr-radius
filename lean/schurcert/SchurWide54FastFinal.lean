import SchurWide54FGuardA
import SchurWide54FGuardB
import SchurWide54FGuardC
import SchurWide54FGuardCt
import SchurWide54FGuardXp
import SchurWide54FGuardXq
import SchurWide54FGuardRp
import SchurWide54FGuardRq
import SchurWide54FGuardYp
import SchurWide54FGuardYq
import SchurWide54FGuardQuad
import SchurWide54FGuardMid
import SchurWide54FGuardLoss
import SchurWide54FGuardComplement
import SchurWide54Binding
import SchurWide54FSolveP
import SchurWide54FSolveQ
import SchurWide54FQuad
import SchurWide54FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode54
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (54+3)) (rawP true 54) (rawQ true 54) (rawDiff true (z 54)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 54 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (54:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode54
