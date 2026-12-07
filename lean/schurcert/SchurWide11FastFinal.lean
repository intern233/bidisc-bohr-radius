import SchurWide11FGuardA
import SchurWide11FGuardB
import SchurWide11FGuardC
import SchurWide11FGuardCt
import SchurWide11FGuardXp
import SchurWide11FGuardXq
import SchurWide11FGuardRp
import SchurWide11FGuardRq
import SchurWide11FGuardYp
import SchurWide11FGuardYq
import SchurWide11FGuardQuad
import SchurWide11FGuardMid
import SchurWide11FGuardLoss
import SchurWide11FGuardComplement
import SchurWide11Binding
import SchurWide11FSolveP
import SchurWide11FSolveQ
import SchurWide11FQuad
import SchurWide11FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode11
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (11+3)) (rawP true 11) (rawQ true 11) (rawDiff true (z 11)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 11 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (11:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode11
