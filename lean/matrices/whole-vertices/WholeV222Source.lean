import WholeV222Final
import PhaseFastGuard
import SubmittedPhasePencil
import Memo96N132MainBasis
import Memo96N132Band3Basis
import Memo96N132Sym3Basis
import Memo96N132Skew3Basis
import Memo96N132IdentityBasis
import Memo96N132InitialBasis
open scoped ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.WholeV222
open FrozenPhase KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
private def basisVal (t : Basis) (im : Bool) : Int :=
  match t, im with
  | .main, false => Memo96N132Main.full
  | .band 3, false => Memo96N132Band3.full
  | .sym 3, false => Memo96N132Sym3.full
  | .skew 3, true => Memo96N132Skew3.full
  | .identity, false => Memo96N132Identity.full
  | .initial, false => Memo96N132Initial.full
  | _, _ => 0
private theorem hmask : (2 * ao.toNat - 1) * repunit2 w (dim recipe222) = rowMask := by decide +kernel
private theorem finger_eq :
    (wholeA : Int) - (ao.toNat : Int) * Int.ofNat (repunit2 w (dim recipe222)) *
      Int.ofNat (repunit2 (w * (dim recipe222 + 1)) (dim recipe222)) =
      evalCore recipe222.terms basisVal := by decide +kernel
theorem submitted_posSemidef : (submittedPencil (originalRecipe ⟨222, by decide⟩)).PosSemidef := by
  change (submittedPencil recipe222).PosSemidef
  have hpd : (complexify (restrict (dim recipe222) (originalPhaseInteger recipe222))).PosDef := by
    apply source_posDef_of_fast_guard recipe222 w (by decide)
      wholeA ao.toNat b c maskB maskC basisVal (by decide) (by decide) (by decide +kernel)
      (by rw [hmask]; exact bounds) _ finger_eq encoded_posDef
    intro t ht
    simp only [recipe222, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Memo96N132Main.from_dyadic_inputs
    · exact Memo96N132Band3.from_dyadic_inputs
    · exact Memo96N132Sym3.from_dyadic_inputs
    · exact Memo96N132Skew3.from_dyadic_inputs
    · exact Memo96N132Identity.from_dyadic_inputs
    · exact Memo96N132Initial.from_dyadic_inputs
  exact submitted_complex_of_doubled recipe222 rfl hpd.posSemidef
end BidiscBohr.Certificate.WholeV222
