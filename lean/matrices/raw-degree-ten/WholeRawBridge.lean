import WholeMatchCore
import WholeRawLink
import LinkResidualPositivity
import LinkCubePositivity
open scoped ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.KernelMatrix
theorem source_matrix_eq {n w z : Nat} {o : Int} (rr : Nat → Nat) (f : Nat → Nat → Int)
    (hrows : allUpTo (fun i => decide (rr i=wordRow n w z i)) n=true)
    (h : ∀ i<n, compareSourceRow n w o (rr i) f i=true) :
    wholeTable (2^(w*(n+1))) (2^w) z o n=restrict n f := by
  apply raw_table_eq
  intro i hi j hj
  have hw := of_decide_eq_true ((allUpTo_spec _ _).mp hrows i hi)
  have hc := of_decide_eq_true ((allUpTo_spec _ _).mp (h i hi) j hj)
  change wordEntry w o (rr i) j=f i j at hc
  rw [hw] at hc
  exact hc
end BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.Certificate.Frozen
open KernelMatrix

theorem original_cube_of_word {w z : Nat} {o : Int} (b : Bool) (k : Fin 63)
    (rr : Nat → Nat)
    (hr : allUpTo (fun i => decide (rr i=wordRow 132 w z i)) 132=true)
    (hf : ∀ i<132,compareSourceRow 132 w o (rr i) (cubeNumer b k) i=true)
    (h : (complexify (wholeTable (2^(w*133)) (2^w) z o 132)).PosDef) : (originalCube b k).PosDef := by
  have ht := source_matrix_eq rr (cubeNumer b k) hr hf
  rw [ht] at h
  exact transfer_to_original_cube b k (cubeNumer b k) (cubeDen k) (by intros;rfl) rfl
    (h.smul (inv_pos.mpr (by
      change (0:ℝ)< ((281474976710656*13843^(degree (k.val+3)):Nat):ℝ)
      positivity)))

theorem original_base_of_word {w z : Nat} {o : Int} (b : Bool) (rr : Nat → Nat)
    (hr : allUpTo (fun i => decide (rr i=wordRow 66 w z i)) 66=true)
    (hf : ∀ i<66,compareSourceRow 66 w o (rr i) (baseNumer b) i=true)
    (h : (complexify (wholeTable (2^(w*67)) (2^w) z o 66)).PosDef) : (originalResidual b).PosDef := by
  have ht := source_matrix_eq rr (baseNumer b) hr hf
  rw [ht] at h
  exact transfer_to_original_residual b (baseNumer b) 3896458102605611008 (by intros;rfl) rfl
    (h.smul (by positivity))

end BidiscBohr.Certificate.Frozen
