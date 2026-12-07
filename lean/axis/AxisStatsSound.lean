import AxisRawLink
import AxisGap
import AxisRawStats

namespace Bohr135.Axis.Input
open Finset BidiscBohr.Original
@[simp] theorem ofSqr (a : Raw.I) : ofI a.sqr=(ofI a).sqr := rfl
@[simp] theorem ofHalf (a : Raw.I) : ofI a.halve=(ofI a).halve := rfl
@[simp] theorem ofRoot (a : Raw.I) : ofI (Raw.I.root a)=(ofI a).root := rfl
@[simp] theorem ofSin (r : Row) : ofI (Raw.sin (rowOf r))=sin r := rfl
@[simp] theorem ofL (G : Grid) (b : Bool) (j k : ℕ) :
    ofI (Raw.left (Raw.lookup G b) j k)=left (lookup G b) j k := by
  by_cases hj : j=0 <;> simp [Raw.left,left,hj]
@[simp] theorem ofD (G : Grid) (b : Bool) (j k : ℕ) :
    ofI (Raw.down (Raw.lookup G b) j k)=down (lookup G b) j k := by
  by_cases hk : k=0 <;> simp [Raw.down,down,hk]
@[simp] theorem ofC (G : Grid) (b : Bool) (j k : ℕ) :
    ofI (Raw.cross (Raw.lookup G b) j k)=cross (lookup G b) j k := by
  by_cases h : j=0 ∨ k=0 <;> simp [Raw.cross,cross,h]
@[simp] theorem ofFamilyAbs (r : Row) (G : Grid) (j k : ℕ) :
    ofI (Raw.familyAbs (rowOf r) G j k)=familyAbs r G j k := by
  simp [Raw.familyAbs,familyAbs,Raw.familyReal,Raw.familyImag,familyReal,familyImag]

theorem ofSum (f : ℕ → Raw.I) (n : ℕ) : ofI (Raw.sumBlocks f n)=sumBlocks (fun j => ofI (f j)) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Raw.sumBlocks,sumBlocks,ih]

theorem raw_sum (r : Row) (G : Grid) (n : ℕ) :
    ofI (Raw.sumBlocks (fun j=>Raw.familyAbs (rowOf r) G j (n-j)) (n+1))=totals r G n := by
  simp [ofSum,totals]

theorem raw_min_le (f : ℕ → Raw.I) {n j : ℕ} (hj : j<n) : Raw.minLower f n≤(f j).lo := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : j=n
    · subst j; exact min_le_right _ _
    · exact (min_le_left _ _).trans (ih (by omega))

noncomputable def storedMin (ss : Raw.LayerStats) (n : ℕ) : ℝ := ((Raw.readStat ss n).min:ℝ)/(Fixed.S:ℝ)

theorem stats_cover (r : Row) (G : Grid) (ss : Raw.LayerStats) (hG : Valid r G)
    (hs : Raw.checkStats (rowOf r) G ss) (x : ℝ) (hx : (parameter r).Inside x) (h0 : 0≤x)
    {n : ℕ} (hn : n≤15) :
      (ofI (Raw.layerInterval ss n)).Inside (coeffLayer (2*Real.arctan x) n) ∧
      ∀ j≤n, storedMin ss n ≤ ‖coeff (2*Real.arctan x) j (n-j)‖ := by
  have ha := List.all_eq_true.mp hs n (List.mem_range.mpr (by omega))
  simp only [Raw.checkStatsAt,Bool.and_eq_true,decide_eq_true_eq] at ha
  have ht := totals_sound r G hG x hx h0 hn
  rw [←raw_sum] at ht
  let a := Raw.sumBlocks (fun j=>Raw.familyAbs (rowOf r) G j (n-j)) (n+1)
  have hleft : ((Raw.readStat ss n).lo:ℝ)≤a.lo := by exact_mod_cast ha.1.1
  have hright : (a.hi:ℝ)≤(Raw.readStat ss n).hi := by exact_mod_cast ha.1.2
  refine ⟨⟨hleft.trans ht.1,ht.2.trans hright⟩,?_⟩
  intro j hj
  have h := ha.2.trans (raw_min_le (fun j => Raw.familyAbs (rowOf r) G j (n-j)) (by omega : j<n+1))
  have ha' := (centered_abs r G hG x hx h0 j (n-j) (by omega)).1
  rw [←ofFamilyAbs] at ha'
  have hS : (0:ℝ)<Fixed.S := by norm_num [Fixed.S]
  apply (div_le_iff₀ hS).mpr
  rw [mul_comm]
  have h' : ((Raw.readStat ss n).min:ℝ)≤(Raw.familyAbs (rowOf r) G j (n-j)).lo := by exact_mod_cast h
  exact h'.trans ha'

#print axioms stats_cover
end Bohr135.Axis.Input
