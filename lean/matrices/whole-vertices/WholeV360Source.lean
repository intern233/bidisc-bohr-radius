import WholeV360Final
import PhaseFastGuard
import SubmittedPhasePencil
import Memo112N132MainBasis
import Memo112N132Band1Basis
import Memo112N132Sym1Basis
import Memo112N132Skew1Basis
import Memo112N132Band0Basis
import Memo112N132Sym0Basis
import Memo112N132Skew0Basis
import Memo112N132IdentityBasis
import Memo112N132InitialBasis
open scoped ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.WholeV360
open FrozenPhase KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
private def basisVal (t : Basis) (im : Bool) : Int :=
  match t, im with
  | .main, false => Memo112N132Main.full
  | .band 1, false => Memo112N132Band1.full
  | .sym 1, false => Memo112N132Sym1.full
  | .skew 1, true => Memo112N132Skew1.full
  | .band 0, false => Memo112N132Band0.full
  | .sym 0, false => Memo112N132Sym0.full
  | .skew 0, true => Memo112N132Skew0.full
  | .identity, false => Memo112N132Identity.full
  | .initial, false => Memo112N132Initial.full
  | _, _ => 0
private theorem hmask : (2 * ao.toNat - 1) * repunit2 w (dim recipe360) = rowMask := by decide +kernel
private theorem finger_eq :
    (wholeA : Int) - (ao.toNat : Int) * Int.ofNat (repunit2 w (dim recipe360)) *
      Int.ofNat (repunit2 (w * (dim recipe360 + 1)) (dim recipe360)) =
      evalCore recipe360.terms basisVal := by decide +kernel
theorem submitted_posSemidef : (submittedPencil (originalRecipe ⟨360, by decide⟩)).PosSemidef := by
  change (submittedPencil recipe360).PosSemidef
  have hpd : (complexify (restrict (dim recipe360) (originalPhaseInteger recipe360))).PosDef := by
    apply source_posDef_of_fast_guard recipe360 w (by decide)
      wholeA ao.toNat b c maskB maskC basisVal (by decide) (by decide) (by decide +kernel)
      (by rw [hmask]; exact bounds) _ finger_eq encoded_posDef
    intro t ht
    simp only [recipe360, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Memo112N132Main.from_dyadic_inputs
    · exact Memo112N132Band1.from_dyadic_inputs
    · exact Memo112N132Sym1.from_dyadic_inputs
    · exact Memo112N132Skew1.from_dyadic_inputs
    · exact Memo112N132Band0.from_dyadic_inputs
    · exact Memo112N132Sym0.from_dyadic_inputs
    · exact Memo112N132Skew0.from_dyadic_inputs
    · exact Memo112N132Identity.from_dyadic_inputs
    · exact Memo112N132Initial.from_dyadic_inputs
  exact submitted_complex_of_doubled recipe360 rfl hpd.posSemidef
end BidiscBohr.Certificate.WholeV360
