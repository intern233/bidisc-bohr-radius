import SchurWide04FGuardA
import SchurWide04FGuardB
import SchurWide04FGuardC
import SchurWide04FGuardCt
import SchurWide04FGuardXp
import SchurWide04FGuardXq
import SchurWide04FGuardRp
import SchurWide04FGuardRq
import SchurWide04FGuardYp
import SchurWide04FGuardYq
import SchurWide04FGuardQuad
import SchurWide04FGuardMid
import SchurWide04FGuardLoss
import SchurWide04FGuardComplement
import SchurWide04Binding
import SchurWide04FSolveP
import SchurWide04FSolveQ
import SchurWide04FQuad
import SchurWide04FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode04
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (4+3)) (rawP true 4) (rawQ true 4) (rawDiff true (z 4)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 4 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (4:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode04
