import SchurWide24FGuardA
import SchurWide24FGuardB
import SchurWide24FGuardC
import SchurWide24FGuardCt
import SchurWide24FGuardXp
import SchurWide24FGuardXq
import SchurWide24FGuardRp
import SchurWide24FGuardRq
import SchurWide24FGuardYp
import SchurWide24FGuardYq
import SchurWide24FGuardQuad
import SchurWide24FGuardMid
import SchurWide24FGuardLoss
import SchurWide24FGuardComplement
import SchurWide24Binding
import SchurWide24FSolveP
import SchurWide24FSolveQ
import SchurWide24FQuad
import SchurWide24FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode24
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (24+3)) (rawP true 24) (rawQ true 24) (rawDiff true (z 24)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 24 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (24:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode24
