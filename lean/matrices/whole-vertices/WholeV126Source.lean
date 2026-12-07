import WholeV126Final
import PhaseFastGuard
import SubmittedPhasePencil
import Memo80N66MainBasis
import Memo80N66Band2Basis
import Memo80N66Sym2Basis
import Memo80N66IdentityBasis
import Memo80N66InitialBasis
open scoped ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.WholeV126
open FrozenPhase KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
private def basisVal (t : Basis) (im : Bool) : Int :=
  match t, im with
  | .main, false => Memo80N66Main.full
  | .band 2, false => Memo80N66Band2.full
  | .sym 2, false => Memo80N66Sym2.full
  | .identity, false => Memo80N66Identity.full
  | .initial, false => Memo80N66Initial.full
  | _, _ => 0
private theorem hmask : (2 * ao.toNat - 1) * repunit2 w (dim recipe126) = rowMask := by decide +kernel
private theorem finger_eq :
    (wholeA : Int) - (ao.toNat : Int) * Int.ofNat (repunit2 w (dim recipe126)) *
      Int.ofNat (repunit2 (w * (dim recipe126 + 1)) (dim recipe126)) =
      evalCore recipe126.terms basisVal := by decide +kernel
theorem submitted_posSemidef : (submittedPencil (originalRecipe ⟨126, by decide⟩)).PosSemidef := by
  change (submittedPencil recipe126).PosSemidef
  have hpd : (complexify (restrict (dim recipe126) (originalPhaseInteger recipe126))).PosDef := by
    apply source_posDef_of_fast_guard recipe126 w (by decide)
      wholeA ao.toNat b c maskB maskC basisVal (by decide) (by decide) (by decide +kernel)
      (by rw [hmask]; exact bounds) _ finger_eq encoded_posDef
    intro t ht
    simp only [recipe126, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Memo80N66Main.from_dyadic_inputs
    · exact Memo80N66Band2.from_dyadic_inputs
    · exact Memo80N66Sym2.from_dyadic_inputs
    · exact Memo80N66Identity.from_dyadic_inputs
    · exact Memo80N66Initial.from_dyadic_inputs
  exact submitted_complex_of_real recipe126 rfl (by decide) hpd.posSemidef
end BidiscBohr.Certificate.WholeV126
