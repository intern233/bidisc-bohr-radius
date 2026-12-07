import SchurWide50FGuardA
import SchurWide50FGuardB
import SchurWide50FGuardC
import SchurWide50FGuardCt
import SchurWide50FGuardXp
import SchurWide50FGuardXq
import SchurWide50FGuardRp
import SchurWide50FGuardRq
import SchurWide50FGuardYp
import SchurWide50FGuardYq
import SchurWide50FGuardQuad
import SchurWide50FGuardMid
import SchurWide50FGuardLoss
import SchurWide50FGuardComplement
import SchurWide50Binding
import SchurWide50FSolveP
import SchurWide50FSolveQ
import SchurWide50FQuad
import SchurWide50FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode50
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (50+3)) (rawP true 50) (rawQ true 50) (rawDiff true (z 50)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 50 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (50:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode50
