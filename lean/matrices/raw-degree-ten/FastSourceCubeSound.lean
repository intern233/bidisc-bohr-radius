import OriginalRowWordSound
import FastSourceCube
import WholeRawBridge
open scoped BigOperators ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.Frozen
open KernelMatrix

theorem complete_original_cube (b : Bool) (k : Fin 63) (f : Nat → Nat → Int)
    (sym : ∀ i<132,∀ j<132,f i j=f j i)
    (blocks : ∀ i<66,∀ j<66, f i j=cubeNumer b k i j ∧
      f i (66+j)=cubeNumer b k i (66+j) ∧
      f (66+i) (66+j)=cubeNumer b k (66+i) (66+j)) :
    ∀ i<132,∀ j<132,f i j=cubeNumer b k i j := by
  intro i hi j hj
  by_cases h1 : i<66 <;> by_cases h2 : j<66
  · exact (blocks i h1 j h2).1
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (by omega : 66 ≤ j)
    subst j
    exact (blocks i h1 r (by omega)).2.1
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (by omega : 66 ≤ i)
    subst i
    rw [sym _ hi _ hj,(blocks j h2 r (by omega)).2.1]
    simp [cubeNumer,h2]
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (by omega : 66 ≤ i)
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (by omega : 66 ≤ j)
    subst i; subst j
    exact (blocks r (by omega) s (by omega)).2.2

theorem original_cube_from_four_rows {w z : Nat} {o : Int} (b : Bool) (k : Fin 63)
    (rr : Nat → Nat) (ss : Nat → FourRows)
    (hr : allUpTo (fun i => decide (rr i=wordRow 132 w z i)) 132=true)
    (hs : ∀ i<66, ss i = originalFour b k i)
    (hcheck : ∀ i<66, fastCubeRow b i w o (4192^(degree (k+3))) (13843^(degree (k+3)))
      (rr i) (rr (66+i)) (ss i) = true)
    (hpos : (complexify (wholeTable (2^(w*133)) (2^w) z o 132)).PosDef) :
    (originalCube b k).PosDef := by
  let f := fun i j => wordEntry w o (rr i) j
  have he : wholeTable (2^(w*133)) (2^w) z o 132=restrict 132 f := by
    apply raw_table_eq
    intro i hi j _
    have h := of_decide_eq_true ((allUpTo_spec _ _).mp hr i hi)
    change _=wordEntry w o (rr i) j
    rw [h]
    rfl
  rw [he] at hpos
  have hsym (i : Nat) (hi : i<132) (j : Nat) (hj : j<132) : f i j=f j i := by
    have HH := hpos.isHermitian.apply (⟨j,hj⟩:Fin 132) (⟨i,hi⟩:Fin 132)
    change starRingEnd ℂ ((f i j:ℤ):ℂ)=((f j i:ℤ):ℂ) at HH
    simp only [map_intCast] at HH
    exact_mod_cast HH
  have hb : ∀ i<132,∀ j<132,f i j=cubeNumer b k i j := by
    apply complete_original_cube b k f hsym
    intro i hi j hj
    have hh := (allUpTo_spec _ _).mp (hcheck i hi) j hj
    rw [hs i hi] at hh
    simp only [fastCubeRow,allUpTo_spec] at *
    change decide (_∧_∧_)=true at hh
    have hc := of_decide_eq_true hh
    simp only [originalFour,rawP_read,rawQ_read,z_read] at hc
    simpa [cubeNumer,rawDiff,hi,hj,f,Nat.add_sub_cancel_left] using hc
  apply transfer_to_original_cube b k f (cubeDen k)
  · intro i j hi hj
    exact hb i hi j hj
  · rfl
  · exact hpos.smul (inv_pos.mpr (by
      change (0:ℝ)< ((281474976710656*13843^(degree (k.val+3)):Nat):ℝ)
      positivity))
end BidiscBohr.Certificate.Frozen
