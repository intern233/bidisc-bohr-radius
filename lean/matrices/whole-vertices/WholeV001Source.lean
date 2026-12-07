import WholeV001Final
import PhaseFastGuard
import SubmittedPhasePencil
import Memo80N132MainBasis
import Memo80N132Band0Basis
import Memo80N132Sym0Basis
import Memo80N132Skew0Basis
import Memo80N132IdentityBasis
import Memo80N132InitialBasis
open scoped ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.WholeV001
open FrozenPhase KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
private def basisVal (t : Basis) (im : Bool) : Int :=
  match t, im with
  | .main, false => Memo80N132Main.full
  | .band 0, false => Memo80N132Band0.full
  | .sym 0, false => Memo80N132Sym0.full
  | .skew 0, true => Memo80N132Skew0.full
  | .identity, false => Memo80N132Identity.full
  | .initial, false => Memo80N132Initial.full
  | _, _ => 0
private theorem hmask : (2 * ao.toNat - 1) * repunit2 w (dim recipe001) = rowMask := by decide +kernel
private theorem finger_eq :
    (wholeA : Int) - (ao.toNat : Int) * Int.ofNat (repunit2 w (dim recipe001)) *
      Int.ofNat (repunit2 (w * (dim recipe001 + 1)) (dim recipe001)) =
      evalCore recipe001.terms basisVal := by decide +kernel
theorem submitted_posSemidef : (submittedPencil (originalRecipe ⟨1, by decide⟩)).PosSemidef := by
  change (submittedPencil recipe001).PosSemidef
  have hpd : (complexify (restrict (dim recipe001) (originalPhaseInteger recipe001))).PosDef := by
    apply source_posDef_of_fast_guard recipe001 w (by decide)
      wholeA ao.toNat b c maskB maskC basisVal (by decide) (by decide) (by decide +kernel)
      (by rw [hmask]; exact bounds) _ finger_eq encoded_posDef
    intro t ht
    simp only [recipe001, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Memo80N132Main.from_dyadic_inputs
    · exact Memo80N132Band0.from_dyadic_inputs
    · exact Memo80N132Sym0.from_dyadic_inputs
    · exact Memo80N132Skew0.from_dyadic_inputs
    · exact Memo80N132Identity.from_dyadic_inputs
    · exact Memo80N132Initial.from_dyadic_inputs
  exact submitted_complex_of_doubled recipe001 rfl hpd.posSemidef
end BidiscBohr.Certificate.WholeV001
