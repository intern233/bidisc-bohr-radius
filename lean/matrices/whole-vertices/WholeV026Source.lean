import WholeV026Final
import PhaseFastGuard
import SubmittedPhasePencil
import Memo96N132MainBasis
import Memo96N132Band0Basis
import Memo96N132Sym0Basis
import Memo96N132Skew0Basis
import Memo96N132IdentityBasis
import Memo96N132InitialBasis
open scoped ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.WholeV026
open FrozenPhase KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
private def basisVal (t : Basis) (im : Bool) : Int :=
  match t, im with
  | .main, false => Memo96N132Main.full
  | .band 0, false => Memo96N132Band0.full
  | .sym 0, false => Memo96N132Sym0.full
  | .skew 0, true => Memo96N132Skew0.full
  | .identity, false => Memo96N132Identity.full
  | .initial, false => Memo96N132Initial.full
  | _, _ => 0
private theorem hmask : (2 * ao.toNat - 1) * repunit2 w (dim recipe026) = rowMask := by decide +kernel
private theorem finger_eq :
    (wholeA : Int) - (ao.toNat : Int) * Int.ofNat (repunit2 w (dim recipe026)) *
      Int.ofNat (repunit2 (w * (dim recipe026 + 1)) (dim recipe026)) =
      evalCore recipe026.terms basisVal := by decide +kernel
theorem submitted_posSemidef : (submittedPencil (originalRecipe ⟨26, by decide⟩)).PosSemidef := by
  change (submittedPencil recipe026).PosSemidef
  have hpd : (complexify (restrict (dim recipe026) (originalPhaseInteger recipe026))).PosDef := by
    apply source_posDef_of_fast_guard recipe026 w (by decide)
      wholeA ao.toNat b c maskB maskC basisVal (by decide) (by decide) (by decide +kernel)
      (by rw [hmask]; exact bounds) _ finger_eq encoded_posDef
    intro t ht
    simp only [recipe026, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Memo96N132Main.from_dyadic_inputs
    · exact Memo96N132Band0.from_dyadic_inputs
    · exact Memo96N132Sym0.from_dyadic_inputs
    · exact Memo96N132Skew0.from_dyadic_inputs
    · exact Memo96N132Identity.from_dyadic_inputs
    · exact Memo96N132Initial.from_dyadic_inputs
  exact submitted_complex_of_doubled recipe026 rfl hpd.posSemidef
end BidiscBohr.Certificate.WholeV026
