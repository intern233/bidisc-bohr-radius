import SchurWide00FGuardA
import SchurWide00FGuardB
import SchurWide00FGuardC
import SchurWide00FGuardCt
import SchurWide00FGuardXp
import SchurWide00FGuardXq
import SchurWide00FGuardRp
import SchurWide00FGuardRq
import SchurWide00FGuardYp
import SchurWide00FGuardYq
import SchurWide00FGuardQuad
import SchurWide00FGuardMid
import SchurWide00FGuardLoss
import SchurWide00FGuardComplement
import SchurWide00Binding
import SchurWide00FSolveP
import SchurWide00FSolveQ
import SchurWide00FQuad
import SchurWide00FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode00
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (0+3)) (rawP true 0) (rawQ true 0) (rawDiff true (z 0)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 0 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (0:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode00
