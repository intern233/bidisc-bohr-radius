import ADMoments
import ADSupportCore
import SCAngleOuter
import PolarSupportComparison
open Matrix Finset Optim.BohrRadius
open scoped BigOperators
namespace Bohr135.Axis.Difference
open BidiscBohr BidiscBohr.Support BidiscBohr.SC BidiscBohr.SupportLayers Raw.Difference
noncomputable section
private theorem range_sum {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ((List.range N).map f).sum = ∑ i ∈ range N, f i := by
  induction N with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]
private theorem range_rect (p : Ind) (f : Ind → ℂ) :
    ((rectIndices p.1 p.2).map f).sum=∑ j ∈ range (p.1+1), ∑ k ∈ range (p.2+1), f (j,k) := by
  simp only [rectIndices,List.map_flatMap,List.map_map,Function.comp_def,flatMap_sum,range_sum]

theorem reindex_conv (N : ℕ) (u v phaseFn : ℕ → ℕ → ℂ) :
    ((simplex N).map (fun p =>
        (((simplex (N-p.1-p.2)).map fun t => v t.1 t.2 * phaseFn (p.1+t.1) (p.2+t.2)).sum) * u p.1 p.2)).sum =
      ((simplex N).map (fun p => phaseFn p.1 p.2 * scalarConv u v p.1 p.2)).sum := by
  let g (w : Ind × Ind) := v w.2.1 w.2.2 * phaseFn (w.1.1+w.2.1) (w.1.2+w.2.2) * u w.1.1 w.1.2
  have L := ((Reindex.perm N).map g).sum_eq
  simp only [Reindex.additions,Reindex.decompositions,List.map_flatMap,List.map_map,Function.comp_def,flatMap_sum] at L
  calc
    _ = _ := ?a
    _ = _ := L
    _ = _ := ?b
  case a =>
    apply congrArg List.sum; apply List.map_congr_left; intro p _
    rw [← List.sum_map_mul_right]
  case b =>
    apply congrArg List.sum; apply List.map_congr_left; intro p _
    rw [scalarConv,← range_rect p (fun q => u q.1 q.2*v (p.1-q.1) (p.2-q.2)),← List.sum_map_mul_left]
    apply congrArg List.sum; apply List.map_congr_left; intro q hq
    have hm := mem_rectIndices hq
    dsimp [g]
    rw [Nat.add_sub_of_le hm.1,Nat.add_sub_of_le hm.2]
    ring

private theorem sum_real {α : Type*} (l : List α) (f : α → ℂ) :
    (l.map fun x => (f x).re).sum=(l.map f).sum.re := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,List.sum_cons,Complex.add_re,ih]

private theorem list_add {α : Type*} (l : List α) (f g : α → ℂ) :
    (l.map (fun x => f x+g x)).sum=(l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons,List.sum_cons,ih]; ring
private theorem list_all2 {α : Type*} (l : List α) (f : Fin 2 → Fin 2 → α → ℂ) :
    (l.map (fun x => ∑ i, ∑ j, f i j x)).sum = ∑ i, ∑ j, (l.map (f i j)).sum := by
  simp only [Fin.sum_univ_two,list_add]


private theorem triangle_perm (n : ℕ) (hn : n≤10) : (simplex n).Perm (qs n) := by
  have test : ∀ i : Fin 11, (simplex i).isPerm (qs i) = true := by decide +kernel
  exact List.isPerm_iff.mp (test ⟨n,by omega⟩)
private theorem head_triangle (n : ℕ) (hn : n≤10) : qs n = (0,0)::nonconstant n := by
  exact (by decide +kernel : ∀ i : Fin 11, qs i = (0,0)::nonconstant i) ⟨n,by omega⟩
private theorem product_zero (θ : ℝ) (p q : ℕ) : angleProduct θ 0 0 p q=0 := by
  cases p <;> cases q <;> simp [angleProduct,xPositions,yPositions,angleLag,flatMap_sum]
private theorem entry_full (θ r : ℝ) (j k p q : ℕ) :
    trueEntry θ r j k p q = ((simplex (10-j-k)).map (fun t => angleProduct θ t.1 t.2 p q *
      ph θ r (j+t.1) (k+t.2))).sum := by
  let n := 10-j-k
  let f := fun t : ℕ × ℕ => angleProduct θ t.1 t.2 p q * ph θ r (j+t.1) (k+t.2)
  change ((nonconstant n).map f).sum = ((simplex n).map f).sum
  have h : n≤10 := by dsimp [n];omega
  rw [((triangle_perm n h).map f).sum_eq,head_triangle n h]
  simp [f,product_zero]
private theorem full_moment (θ r : ℝ) (a : Fin 2 → Fin 2 → ℕ → ℕ → ℂ) :
  ((qs 9).map (fun p => momentValue a 1 p (termMatrix θ r p))).sum =
  ((simplex 10).map (fun p => momentValue a 1 p (termMatrix θ r p))).sum := by
  let f := fun p => momentValue a 1 p (termMatrix θ r p)
  change ((qs 9).map f).sum=((simplex 10).map f).sum
  rw [((triangle_perm 10 le_rfl).map f).sum_eq]
  have split : qs 10 = qs 9 ++ (List.range 11).map (fun j => (j,10-j)) := by decide +kernel
  rw [split,List.map_append,List.sum_append]
  have h : (((List.range 11).map (fun j => (j,10-j))).map f).sum=0 := by
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hj
    have h' : 10-n-(10-n)=0 := Nat.sub_self _
    simp [f,termMatrix,trueEntry,h',nonconstant,qs,momentValue]
  rw [h,add_zero]

theorem ten_moment_reindex (θ r : ℝ) (a : Fin 2 → Fin 2 → ℕ → ℕ → ℂ) :
    ((qs 9).map (fun p => momentValue a 1 p (termMatrix θ r p))).sum =
    truncSupport (allConvolution a (angleProduct θ)) (ph θ r) 10 := by
  let s := simplex 10
  let U (i j : Fin 2) (p : Ind) := trueEntry θ r p.1 p.2 i j*a i j p.1 p.2
  let V (i j : Fin 2) (p : Ind) := ph θ r p.1 p.2*scalarConv (a i j) (fun x y => angleProduct θ x y i j) p.1 p.2
  have eq (i j : Fin 2) : (s.map (U i j)).sum=(s.map (V i j)).sum := by
    simpa only [s,U,V,entry_full] using reindex_conv 10 (a i j) (fun x y => angleProduct θ x y i j) (ph θ r)
  have S (p : Ind) : momentValue a 1 p (fun i j => trueEntry θ r p.1 p.2 i j) =
      (2*(∑ i : Fin 2, ∑ j : Fin 2, U i j p)).re := by
    simp only [momentValue,U,Complex.ofReal_one,one_pow,mul_one,Finset.mul_sum]
    apply congrArg Complex.re; apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring
  have Vsum (p : Ind) : 2*(∑ i : Fin 2, ∑ j : Fin 2, V i j p) = ph θ r p.1 p.2*allConvolution a (angleProduct θ) p.1 p.2 := by
    simp only [V,allConvolution,Finset.mul_sum]; ring_nf
  let f (p : Ind) := (ph θ r p.1 p.2*allConvolution a (angleProduct θ) p.1 p.2).re
  have h1 : ((qs 9).map (fun p => momentValue a 1 p (termMatrix θ r p))).sum=(s.map f).sum := by
    rw [full_moment]
    unfold termMatrix
    simp_rw [S]
    rw [sum_real]
    dsimp only [f]
    rw [sum_real]
    apply congrArg Complex.re
    change (s.map _).sum=_
    rw [List.sum_map_mul_left,list_all2]
    simp_rw [eq]
    rw [← list_all2,← List.sum_map_mul_left]
    simp_rw [Vsum]
  rw [h1,((triangle_perm 10 (by decide)).map f).sum_eq]
  simp only [qs,List.map_flatMap,List.map_map,Function.comp_def,flatMap_sum,range_sum]
  unfold truncSupport
  apply Finset.sum_congr rfl; intro d _
  simp only [signedLayer,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

#print axioms ten_moment_reindex
end
end Bohr135.Axis.Difference
