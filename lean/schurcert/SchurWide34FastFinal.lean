import SchurWide34FGuardA
import SchurWide34FGuardB
import SchurWide34FGuardC
import SchurWide34FGuardCt
import SchurWide34FGuardXp
import SchurWide34FGuardXq
import SchurWide34FGuardRp
import SchurWide34FGuardRq
import SchurWide34FGuardYp
import SchurWide34FGuardYq
import SchurWide34FGuardQuad
import SchurWide34FGuardMid
import SchurWide34FGuardLoss
import SchurWide34FGuardComplement
import SchurWide34Binding
import SchurWide34FSolveP
import SchurWide34FSolveQ
import SchurWide34FQuad
import SchurWide34FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode34
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (34+3)) (rawP true 34) (rawQ true 34) (rawDiff true (z 34)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 34 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (34:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode34
