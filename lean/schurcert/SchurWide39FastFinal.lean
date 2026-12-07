import SchurWide39FGuardA
import SchurWide39FGuardB
import SchurWide39FGuardC
import SchurWide39FGuardCt
import SchurWide39FGuardXp
import SchurWide39FGuardXq
import SchurWide39FGuardRp
import SchurWide39FGuardRq
import SchurWide39FGuardYp
import SchurWide39FGuardYq
import SchurWide39FGuardQuad
import SchurWide39FGuardMid
import SchurWide39FGuardLoss
import SchurWide39FGuardComplement
import SchurWide39Binding
import SchurWide39FSolveP
import SchurWide39FSolveQ
import SchurWide39FQuad
import SchurWide39FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode39
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (39+3)) (rawP true 39) (rawQ true 39) (rawDiff true (z 39)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 39 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (39:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode39
