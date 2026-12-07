import SchurWide47FGuardA
import SchurWide47FGuardB
import SchurWide47FGuardC
import SchurWide47FGuardCt
import SchurWide47FGuardXp
import SchurWide47FGuardXq
import SchurWide47FGuardRp
import SchurWide47FGuardRq
import SchurWide47FGuardYp
import SchurWide47FGuardYq
import SchurWide47FGuardQuad
import SchurWide47FGuardMid
import SchurWide47FGuardLoss
import SchurWide47FGuardComplement
import SchurWide47Binding
import SchurWide47FSolveP
import SchurWide47FSolveQ
import SchurWide47FQuad
import SchurWide47FRound
import SchurWideTransfer
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode47
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem certified : ∃ w : RowPacket, ModeFacts (degree (47+3)) (rawP true 47) (rawQ true 47) (rawDiff true (z 47)) w ∧ ∀ i j : Fin 66,w.mid i j=mids 47 i j := by
  have s : Specs packet := ⟨word_sound a aFastOK,word_sound b bFastOK,word_sound c cFastOK,word_sound ct ctFastOK,word_sound xp xpFastOK,word_sound xq xqFastOK,word_sound rp rpFastOK,word_sound rq rqFastOK,word_sound yp ypFastOK,word_sound yq yqFastOK,word_sound quad quadFastOK,word_sound mid midFastOK,word_sound loss lossFastOK,word_sound complement complementFastOK⟩
  exact original_mode (47:Fin 63) packet (mode_sound _ _ s fSolveP fSolveQ fQuad fRound fSize) aBoundToOriginal bBoundToOriginal cBoundToOriginal midBoundToOriginal
#print axioms certified
end BidiscBohr.SchurCert.Whole.Mode47
