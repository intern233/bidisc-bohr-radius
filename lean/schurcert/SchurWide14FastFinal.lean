import SchurWide14FGuardA
import SchurWide14FGuardB
import SchurWide14FGuardC
import SchurWide14FGuardCt
import SchurWide14FGuardXp
import SchurWide14FGuardXq
import SchurWide14FGuardRp
import SchurWide14FGuardRq
import SchurWide14FGuardYp
import SchurWide14FGuardYq
import SchurWide14FGuardQuad
import SchurWide14FGuardMid
import SchurWide14FGuardLoss
import SchurWide14FGuardComplement
import SchurWide14Binding
import SchurWide14FSolveP
import SchurWide14FSolveQ
import SchurWide14FQuad
import SchurWide14FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode14
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (14+3)) (rawP true 14) (rawQ true 14) (rawDiff true (z 14)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 14 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (14:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode14
