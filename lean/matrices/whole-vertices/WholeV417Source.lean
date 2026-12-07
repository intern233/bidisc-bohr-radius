import WholeV417Final
import PhaseFastGuard
import SubmittedPhasePencil
import Memo96N132MainBasis
import Memo96N132Band1Basis
import Memo96N132Sym1Basis
import Memo96N132Skew1Basis
import Memo96N132IdentityBasis
import Memo96N132ObservationrealBasis
import Memo96N132ObservationimagBasis
open scoped ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.WholeV417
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
  | .identity, false => Memo96N132Identity.full
  | .observationReal, false => Memo96N132Observationreal.full
  | .observationImag, true => Memo96N132Observationimag.full
  | _, _ => 0
private theorem hmask : (2 * ao.toNat - 1) * repunit2 w (dim recipe417) = rowMask := by decide +kernel
private theorem finger_eq :
    (wholeA : Int) - (ao.toNat : Int) * Int.ofNat (repunit2 w (dim recipe417)) *
      Int.ofNat (repunit2 (w * (dim recipe417 + 1)) (dim recipe417)) =
      evalCore recipe417.terms basisVal := by decide +kernel
theorem submitted_posSemidef : (submittedPencil (originalRecipe ⟨417, by decide⟩)).PosSemidef := by
  change (submittedPencil recipe417).PosSemidef
  have hpd : (complexify (restrict (dim recipe417) (originalPhaseInteger recipe417))).PosDef := by
    apply source_posDef_of_fast_guard recipe417 w (by decide)
      wholeA ao.toNat b c maskB maskC basisVal (by decide) (by decide) (by decide +kernel)
      (by rw [hmask]; exact bounds) _ finger_eq encoded_posDef
    intro t ht
    simp only [recipe417, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Memo96N132Main.from_dyadic_inputs
    · exact Memo96N132Band1.from_dyadic_inputs
    · exact Memo96N132Sym1.from_dyadic_inputs
    · exact Memo96N132Skew1.from_dyadic_inputs
    · exact Memo96N132Identity.from_dyadic_inputs
    · exact Memo96N132Observationreal.from_dyadic_inputs
    · exact Memo96N132Observationimag.from_dyadic_inputs
  exact submitted_complex_of_doubled recipe417 rfl hpd.posSemidef
end BidiscBohr.Certificate.WholeV417
