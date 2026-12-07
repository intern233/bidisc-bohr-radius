import SchurWide43FGuardA
import SchurWide43FGuardB
import SchurWide43FGuardC
import SchurWide43FGuardCt
import SchurWide43FGuardXp
import SchurWide43FGuardXq
import SchurWide43FGuardRp
import SchurWide43FGuardRq
import SchurWide43FGuardYp
import SchurWide43FGuardYq
import SchurWide43FGuardQuad
import SchurWide43FGuardMid
import SchurWide43FGuardLoss
import SchurWide43FGuardComplement
import SchurWide43Binding
import SchurWide43FSolveP
import SchurWide43FSolveQ
import SchurWide43FQuad
import SchurWide43FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode43
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (43+3)) (rawP true 43) (rawQ true 43) (rawDiff true (z 43)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 43 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (43:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode43
