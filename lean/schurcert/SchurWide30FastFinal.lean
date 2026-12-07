import SchurWide30FGuardA
import SchurWide30FGuardB
import SchurWide30FGuardC
import SchurWide30FGuardCt
import SchurWide30FGuardXp
import SchurWide30FGuardXq
import SchurWide30FGuardRp
import SchurWide30FGuardRq
import SchurWide30FGuardYp
import SchurWide30FGuardYq
import SchurWide30FGuardQuad
import SchurWide30FGuardMid
import SchurWide30FGuardLoss
import SchurWide30FGuardComplement
import SchurWide30Binding
import SchurWide30FSolveP
import SchurWide30FSolveQ
import SchurWide30FQuad
import SchurWide30FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode30
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (30+3)) (rawP true 30) (rawQ true 30) (rawDiff true (z 30)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 30 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (30:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode30
