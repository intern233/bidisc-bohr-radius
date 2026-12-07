import WholeV227Final
import PhaseFastGuard
import SubmittedPhasePencil
import Memo80N132MainBasis
import Memo80N132Band4Basis
import Memo80N132Sym4Basis
import Memo80N132Skew4Basis
import Memo80N132IdentityBasis
import Memo80N132InitialBasis
open scoped ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.WholeV227
open FrozenPhase KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
private def basisVal (t : Basis) (im : Bool) : Int :=
  match t, im with
  | .main, false => Memo80N132Main.full
  | .band 4, false => Memo80N132Band4.full
  | .sym 4, false => Memo80N132Sym4.full
  | .skew 4, true => Memo80N132Skew4.full
  | .identity, false => Memo80N132Identity.full
  | .initial, false => Memo80N132Initial.full
  | _, _ => 0
private theorem hmask : (2 * ao.toNat - 1) * repunit2 w (dim recipe227) = rowMask := by decide +kernel
private theorem finger_eq :
    (wholeA : Int) - (ao.toNat : Int) * Int.ofNat (repunit2 w (dim recipe227)) *
      Int.ofNat (repunit2 (w * (dim recipe227 + 1)) (dim recipe227)) =
      evalCore recipe227.terms basisVal := by decide +kernel
theorem submitted_posSemidef : (submittedPencil (originalRecipe ⟨227, by decide⟩)).PosSemidef := by
  change (submittedPencil recipe227).PosSemidef
  have hpd : (complexify (restrict (dim recipe227) (originalPhaseInteger recipe227))).PosDef := by
    apply source_posDef_of_fast_guard recipe227 w (by decide)
      wholeA ao.toNat b c maskB maskC basisVal (by decide) (by decide) (by decide +kernel)
      (by rw [hmask]; exact bounds) _ finger_eq encoded_posDef
    intro t ht
    simp only [recipe227, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Memo80N132Main.from_dyadic_inputs
    · exact Memo80N132Band4.from_dyadic_inputs
    · exact Memo80N132Sym4.from_dyadic_inputs
    · exact Memo80N132Skew4.from_dyadic_inputs
    · exact Memo80N132Identity.from_dyadic_inputs
    · exact Memo80N132Initial.from_dyadic_inputs
  exact submitted_complex_of_doubled recipe227 rfl hpd.posSemidef
end BidiscBohr.Certificate.WholeV227
