import WholeV390Final
import PhaseFastGuard
import SubmittedPhasePencil
import Memo96N132MainBasis
import Memo96N132Band1Basis
import Memo96N132Sym1Basis
import Memo96N132Skew1Basis
import Memo96N132Band5Basis
import Memo96N132Sym5Basis
import Memo96N132Skew5Basis
import Memo96N132IdentityBasis
import Memo96N132InitialBasis
open scoped ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.WholeV390
open FrozenPhase KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
private def basisVal (t : Basis) (im : Bool) : Int :=
  match t, im with
  | .main, false => Memo96N132Main.full
  | .band 1, false => Memo96N132Band1.full
  | .sym 1, false => Memo96N132Sym1.full
  | .skew 1, true => Memo96N132Skew1.full
  | .band 5, false => Memo96N132Band5.full
  | .sym 5, false => Memo96N132Sym5.full
  | .skew 5, true => Memo96N132Skew5.full
  | .identity, false => Memo96N132Identity.full
  | .initial, false => Memo96N132Initial.full
  | _, _ => 0
private theorem hmask : (2 * ao.toNat - 1) * repunit2 w (dim recipe390) = rowMask := by decide +kernel
private theorem finger_eq :
    (wholeA : Int) - (ao.toNat : Int) * Int.ofNat (repunit2 w (dim recipe390)) *
      Int.ofNat (repunit2 (w * (dim recipe390 + 1)) (dim recipe390)) =
      evalCore recipe390.terms basisVal := by decide +kernel
theorem submitted_posSemidef : (submittedPencil (originalRecipe ⟨390, by decide⟩)).PosSemidef := by
  change (submittedPencil recipe390).PosSemidef
  have hpd : (complexify (restrict (dim recipe390) (originalPhaseInteger recipe390))).PosDef := by
    apply source_posDef_of_fast_guard recipe390 w (by decide)
      wholeA ao.toNat b c maskB maskC basisVal (by decide) (by decide) (by decide +kernel)
      (by rw [hmask]; exact bounds) _ finger_eq encoded_posDef
    intro t ht
    simp only [recipe390, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Memo96N132Main.from_dyadic_inputs
    · exact Memo96N132Band1.from_dyadic_inputs
    · exact Memo96N132Sym1.from_dyadic_inputs
    · exact Memo96N132Skew1.from_dyadic_inputs
    · exact Memo96N132Band5.from_dyadic_inputs
    · exact Memo96N132Sym5.from_dyadic_inputs
    · exact Memo96N132Skew5.from_dyadic_inputs
    · exact Memo96N132Identity.from_dyadic_inputs
    · exact Memo96N132Initial.from_dyadic_inputs
  exact submitted_complex_of_doubled recipe390 rfl hpd.posSemidef
end BidiscBohr.Certificate.WholeV390
