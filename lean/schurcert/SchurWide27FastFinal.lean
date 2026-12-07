import SchurWide27FGuardA
import SchurWide27FGuardB
import SchurWide27FGuardC
import SchurWide27FGuardCt
import SchurWide27FGuardXp
import SchurWide27FGuardXq
import SchurWide27FGuardRp
import SchurWide27FGuardRq
import SchurWide27FGuardYp
import SchurWide27FGuardYq
import SchurWide27FGuardQuad
import SchurWide27FGuardMid
import SchurWide27FGuardLoss
import SchurWide27FGuardComplement
import SchurWide27Binding
import SchurWide27FSolveP
import SchurWide27FSolveQ
import SchurWide27FQuad
import SchurWide27FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode27
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (27+3)) (rawP true 27) (rawQ true 27) (rawDiff true (z 27)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 27 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (27:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode27
