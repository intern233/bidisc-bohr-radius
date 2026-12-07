import WholeV503Final
import PhaseFastGuard
import SubmittedPhasePencil
import Memo144N130MainBasis
import Memo144N130Band0Basis
import Memo144N130Sym0Basis
import Memo144N130Skew0Basis
import Memo144N130Band1Basis
import Memo144N130Sym1Basis
import Memo144N130Skew1Basis
import Memo144N130Band2Basis
import Memo144N130Sym2Basis
import Memo144N130Skew2Basis
import Memo144N130Band3Basis
import Memo144N130Sym3Basis
import Memo144N130Skew3Basis
import Memo144N130Band4Basis
import Memo144N130Sym4Basis
import Memo144N130Skew4Basis
import Memo144N130Band5Basis
import Memo144N130Sym5Basis
import Memo144N130Skew5Basis
import Memo144N130Band6Basis
import Memo144N130Sym6Basis
import Memo144N130Skew6Basis
import Memo144N130IdentityBasis
import Memo144N130HeadBasis
open scoped ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.WholeV503
open FrozenPhase KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
private def basisVal (t : Basis) (im : Bool) : Int :=
  match t, im with
  | .main, false => Memo144N130Main.full
  | .band 0, false => Memo144N130Band0.full
  | .sym 0, false => Memo144N130Sym0.full
  | .skew 0, true => Memo144N130Skew0.full
  | .band 1, false => Memo144N130Band1.full
  | .sym 1, false => Memo144N130Sym1.full
  | .skew 1, true => Memo144N130Skew1.full
  | .band 2, false => Memo144N130Band2.full
  | .sym 2, false => Memo144N130Sym2.full
  | .skew 2, true => Memo144N130Skew2.full
  | .band 3, false => Memo144N130Band3.full
  | .sym 3, false => Memo144N130Sym3.full
  | .skew 3, true => Memo144N130Skew3.full
  | .band 4, false => Memo144N130Band4.full
  | .sym 4, false => Memo144N130Sym4.full
  | .skew 4, true => Memo144N130Skew4.full
  | .band 5, false => Memo144N130Band5.full
  | .sym 5, false => Memo144N130Sym5.full
  | .skew 5, true => Memo144N130Skew5.full
  | .band 6, false => Memo144N130Band6.full
  | .sym 6, false => Memo144N130Sym6.full
  | .skew 6, true => Memo144N130Skew6.full
  | .identity, false => Memo144N130Identity.full
  | .head, false => Memo144N130Head.full
  | _, _ => 0
private theorem hmask : (2 * ao.toNat - 1) * repunit2 w (dim recipe503) = rowMask := by decide +kernel
private theorem finger_eq :
    (wholeA : Int) - (ao.toNat : Int) * Int.ofNat (repunit2 w (dim recipe503)) *
      Int.ofNat (repunit2 (w * (dim recipe503 + 1)) (dim recipe503)) =
      evalCore recipe503.terms basisVal := by decide +kernel
theorem submitted_posSemidef : (submittedPencil (originalRecipe ⟨503, by decide⟩)).PosSemidef := by
  change (submittedPencil recipe503).PosSemidef
  have hpd : (complexify (restrict (dim recipe503) (originalPhaseInteger recipe503))).PosDef := by
    apply source_posDef_of_fast_guard recipe503 w (by decide)
      wholeA ao.toNat b c maskB maskC basisVal (by decide) (by decide) (by decide +kernel)
      (by rw [hmask]; exact bounds) _ finger_eq encoded_posDef
    intro t ht
    simp only [recipe503, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Memo144N130Main.from_dyadic_inputs
    · exact Memo144N130Band0.from_dyadic_inputs
    · exact Memo144N130Sym0.from_dyadic_inputs
    · exact Memo144N130Skew0.from_dyadic_inputs
    · exact Memo144N130Band1.from_dyadic_inputs
    · exact Memo144N130Sym1.from_dyadic_inputs
    · exact Memo144N130Skew1.from_dyadic_inputs
    · exact Memo144N130Band2.from_dyadic_inputs
    · exact Memo144N130Sym2.from_dyadic_inputs
    · exact Memo144N130Skew2.from_dyadic_inputs
    · exact Memo144N130Band3.from_dyadic_inputs
    · exact Memo144N130Sym3.from_dyadic_inputs
    · exact Memo144N130Skew3.from_dyadic_inputs
    · exact Memo144N130Band4.from_dyadic_inputs
    · exact Memo144N130Sym4.from_dyadic_inputs
    · exact Memo144N130Skew4.from_dyadic_inputs
    · exact Memo144N130Band5.from_dyadic_inputs
    · exact Memo144N130Sym5.from_dyadic_inputs
    · exact Memo144N130Skew5.from_dyadic_inputs
    · exact Memo144N130Band6.from_dyadic_inputs
    · exact Memo144N130Sym6.from_dyadic_inputs
    · exact Memo144N130Skew6.from_dyadic_inputs
    · exact Memo144N130Identity.from_dyadic_inputs
    · exact Memo144N130Head.from_dyadic_inputs
  exact submitted_complex_of_doubled recipe503 rfl hpd.posSemidef
end BidiscBohr.Certificate.WholeV503
