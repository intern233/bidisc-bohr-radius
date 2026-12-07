import WholeV190Final
import PhaseFastGuard
import SubmittedPhasePencil
import Memo112N132MainBasis
import Memo112N132Band3Basis
import Memo112N132Sym3Basis
import Memo112N132Skew3Basis
import Memo112N132IdentityBasis
import Memo112N132InitialBasis
open scoped ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.WholeV190
open FrozenPhase KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
private def basisVal (t : Basis) (im : Bool) : Int :=
  match t, im with
  | .main, false => Memo112N132Main.full
  | .band 3, false => Memo112N132Band3.full
  | .sym 3, false => Memo112N132Sym3.full
  | .skew 3, true => Memo112N132Skew3.full
  | .identity, false => Memo112N132Identity.full
  | .initial, false => Memo112N132Initial.full
  | _, _ => 0
private theorem hmask : (2 * ao.toNat - 1) * repunit2 w (dim recipe190) = rowMask := by decide +kernel
private theorem finger_eq :
    (wholeA : Int) - (ao.toNat : Int) * Int.ofNat (repunit2 w (dim recipe190)) *
      Int.ofNat (repunit2 (w * (dim recipe190 + 1)) (dim recipe190)) =
      evalCore recipe190.terms basisVal := by decide +kernel
theorem submitted_posSemidef : (submittedPencil (originalRecipe ⟨190, by decide⟩)).PosSemidef := by
  change (submittedPencil recipe190).PosSemidef
  have hpd : (complexify (restrict (dim recipe190) (originalPhaseInteger recipe190))).PosDef := by
    apply source_posDef_of_fast_guard recipe190 w (by decide)
      wholeA ao.toNat b c maskB maskC basisVal (by decide) (by decide) (by decide +kernel)
      (by rw [hmask]; exact bounds) _ finger_eq encoded_posDef
    intro t ht
    simp only [recipe190, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Memo112N132Main.from_dyadic_inputs
    · exact Memo112N132Band3.from_dyadic_inputs
    · exact Memo112N132Sym3.from_dyadic_inputs
    · exact Memo112N132Skew3.from_dyadic_inputs
    · exact Memo112N132Identity.from_dyadic_inputs
    · exact Memo112N132Initial.from_dyadic_inputs
  exact submitted_complex_of_doubled recipe190 rfl hpd.posSemidef
end BidiscBohr.Certificate.WholeV190
