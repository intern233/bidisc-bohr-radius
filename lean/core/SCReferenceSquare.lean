import SCReference
import FormalReciprocal
import Mathlib.Algebra.BigOperators.Ring.List
noncomputable section
namespace BidiscBohr.SC

theorem mem_rectIndices {v : ℕ × ℕ} {j k : ℕ} (h : v ∈ rectIndices j k) : v.1≤j ∧ v.2≤k := by
  obtain ⟨x,hx,hv⟩ := List.mem_flatMap.mp h
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
  exact ⟨Nat.le_of_lt_succ (List.mem_range.mp hx),Nat.le_of_lt_succ (List.mem_range.mp hy)⟩

def referenceSquare (j k : ℕ) : ℝ :=
  ((rectIndices j k).map (fun v =>
    reciprocalCoeff (Real.cos referenceAngle) v.1 v.2 *
      reciprocalCoeff (Real.cos referenceAngle) (j-v.1) (k-v.2))).sum

theorem squareBasis_reference (j k : ℕ) (hn : j+k≤12) :
    (squareBasis j k:ℝ)=(D:ℝ)^(j+k)*referenceSquare j k := by
  rw [(checkedBasis j k hn).2.1,calcSquare,Int.cast_list_sum,List.map_map,referenceSquare,
    ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  obtain ⟨hx,hy⟩ := mem_rectIndices hv
  change ((basis v.1 v.2*basis (j-v.1) (k-v.2):ℤ):ℝ)=_
  rw [Int.cast_mul,basis_reference _ _ (by omega),basis_reference _ _ (by omega)]
  have e : v.1+v.2+(j-v.1+(k-v.2))=j+k := by omega
  calc
    _ = ((D:ℝ)^(v.1+v.2)*(D:ℝ)^(j-v.1+(k-v.2)))*(reciprocalCoeff (Real.cos referenceAngle) v.1 v.2 * reciprocalCoeff (Real.cos referenceAngle) (j-v.1) (k-v.2)) := by ring
    _ = _ := by rw [← pow_add,e]

theorem flatMap_sum {A M : Type*} [AddMonoid M] (l : List A) (f : A → List M) :
    (l.flatMap f).sum=(l.map (fun x => (f x).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem range_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

/-- The usual double antidiagonal product in the nested formal power series. -/
theorem referenceSquare_formal (j k : ℕ) :
    referenceSquare j k = PowerSeries.coeff k (PowerSeries.coeff j
      (inverseDenominatorSeries (Real.cos referenceAngle)^2)) := by
  rw [pow_two,PowerSeries.coeff_mul,map_sum,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    inverseDenominatorSeries_coeff]
  simp only [referenceSquare,rectIndices,List.map_flatMap,List.map_map,Function.comp_def,flatMap_sum,range_sum]
#print axioms squareBasis_reference
#print axioms referenceSquare_formal
end BidiscBohr.SC
