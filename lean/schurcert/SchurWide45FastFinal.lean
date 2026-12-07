import SchurWide45FGuardA
import SchurWide45FGuardB
import SchurWide45FGuardC
import SchurWide45FGuardCt
import SchurWide45FGuardXp
import SchurWide45FGuardXq
import SchurWide45FGuardRp
import SchurWide45FGuardRq
import SchurWide45FGuardYp
import SchurWide45FGuardYq
import SchurWide45FGuardQuad
import SchurWide45FGuardMid
import SchurWide45FGuardLoss
import SchurWide45FGuardComplement
import SchurWide45Binding
import SchurWide45FSolveP
import SchurWide45FSolveQ
import SchurWide45FQuad
import SchurWide45FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode45
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (45+3)) (rawP true 45) (rawQ true 45) (rawDiff true (z 45)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 45 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (45:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode45
