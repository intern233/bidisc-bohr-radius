import WholeV312Final
import PhaseFastGuard
import SubmittedPhasePencil
import Memo112N132MainBasis
import Memo112N132Band6Basis
import Memo112N132Sym6Basis
import Memo112N132Skew6Basis
import Memo112N132IdentityBasis
import Memo112N132InitialBasis
open scoped ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.WholeV312
open FrozenPhase KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
private def basisVal (t : Basis) (im : Bool) : Int :=
  match t, im with
  | .main, false => Memo112N132Main.full
  | .band 6, false => Memo112N132Band6.full
  | .sym 6, false => Memo112N132Sym6.full
  | .skew 6, true => Memo112N132Skew6.full
  | .identity, false => Memo112N132Identity.full
  | .initial, false => Memo112N132Initial.full
  | _, _ => 0
private theorem hmask : (2 * ao.toNat - 1) * repunit2 w (dim recipe312) = rowMask := by decide +kernel
private theorem finger_eq :
    (wholeA : Int) - (ao.toNat : Int) * Int.ofNat (repunit2 w (dim recipe312)) *
      Int.ofNat (repunit2 (w * (dim recipe312 + 1)) (dim recipe312)) =
      evalCore recipe312.terms basisVal := by decide +kernel
theorem submitted_posSemidef : (submittedPencil (originalRecipe ⟨312, by decide⟩)).PosSemidef := by
  change (submittedPencil recipe312).PosSemidef
  have hpd : (complexify (restrict (dim recipe312) (originalPhaseInteger recipe312))).PosDef := by
    apply source_posDef_of_fast_guard recipe312 w (by decide)
      wholeA ao.toNat b c maskB maskC basisVal (by decide) (by decide) (by decide +kernel)
      (by rw [hmask]; exact bounds) _ finger_eq encoded_posDef
    intro t ht
    simp only [recipe312, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Memo112N132Main.from_dyadic_inputs
    · exact Memo112N132Band6.from_dyadic_inputs
    · exact Memo112N132Sym6.from_dyadic_inputs
    · exact Memo112N132Skew6.from_dyadic_inputs
    · exact Memo112N132Identity.from_dyadic_inputs
    · exact Memo112N132Initial.from_dyadic_inputs
  exact submitted_complex_of_doubled recipe312 rfl hpd.posSemidef
end BidiscBohr.Certificate.WholeV312
