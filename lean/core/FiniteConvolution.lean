import SimplexReindex
import SCReferenceSquare
import RadialFunctional
import BidiscConvolution
import ReferenceScalarTail
open Matrix Finset Optim.BohrRadius
open scoped BigOperators
namespace BidiscBohr.Support
open SC SupportLayers
noncomputable section
private theorem range_sum {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ((List.range N).map f).sum = ∑ i ∈ range N, f i := by
  induction N with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]
private theorem range_rect (p : Ind) (f : Ind → ℂ) :
    ((rectIndices p.1 p.2).map f).sum=∑ j ∈ range (p.1+1), ∑ k ∈ range (p.2+1), f (j,k) := by
  simp only [rectIndices,List.map_flatMap,List.map_map,Function.comp_def,flatMap_sum,range_sum]

theorem finite_convolution (u v phaseFn : ℕ → ℕ → ℂ) :
    ((simplex 12).map (fun p =>
        (((simplex (12-p.1-p.2)).map fun t => v t.1 t.2 * phaseFn (p.1+t.1) (p.2+t.2)).sum) * u p.1 p.2)).sum =
      ((simplex 12).map (fun p => phaseFn p.1 p.2 * scalarConv u v p.1 p.2)).sum := by
  let g (w : Ind × Ind) := v w.2.1 w.2.2 * phaseFn (w.1.1+w.2.1) (w.1.2+w.2.2) * u w.1.1 w.1.2
  have L := (Reindex.perm12.map g).sum_eq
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

def allConvolution (a : Fin 2 → Fin 2 → ℕ → ℕ → ℂ) (A : ℕ → ℕ → ℕ → ℕ → ℂ) (j k : ℕ) : ℂ :=
  2 * ∑ i : Fin 2, ∑ l : Fin 2, scalarConv (a i l) (fun x y => A x y i l) j k

theorem moment_reindex (A : ℕ → ℕ → ℕ → ℕ → ℂ) (r : ℝ) (a : Fin 2 → Fin 2 → ℕ → ℕ → ℂ) :
    totalMoment A r 1 a = ∑ d ∈ range 13, signedLayer (allConvolution a A) (rawPhase r) d := by
  let s := simplex 12
  let U (i j : Fin 2) (p : Ind) := symbolEntry A r p.1 p.2 i j*a i j p.1 p.2
  let V (i j : Fin 2) (p : Ind) := rawPhase r p.1 p.2*scalarConv (a i j) (fun x y => A x y i j) p.1 p.2
  have eq (i j : Fin 2) : (s.map (U i j)).sum=(s.map (V i j)).sum := finite_convolution (a i j) (fun x y => A x y i j) (rawPhase r)
  have S (p : Ind) : momentValue a 1 p (fun i j => symbolEntry A r p.1 p.2 i j) =
      (2*(∑ i : Fin 2, ∑ j : Fin 2, U i j p)).re := by
    simp only [momentValue,U,Complex.ofReal_one,one_pow,mul_one,Finset.mul_sum]
    apply congrArg Complex.re; apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring
  have Vsum (p : Ind) : 2*(∑ i : Fin 2, ∑ j : Fin 2, V i j p) = rawPhase r p.1 p.2*allConvolution a A p.1 p.2 := by
    simp only [V,allConvolution,Finset.mul_sum]; ring_nf
  let f (p : Ind) := (rawPhase r p.1 p.2*allConvolution a A p.1 p.2).re
  have h1 : totalMoment A r 1 a=(s.map f).sum := by
    unfold totalMoment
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
  rw [h1,(Reindex.degrees12.map f).sum_eq]
  simp only [Reindex.degrees,List.map_flatMap,List.map_map,Function.comp_def,flatMap_sum,range_sum]
  apply Finset.sum_congr rfl; intro d _
  simp only [signedLayer,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

#print axioms moment_reindex
end
end BidiscBohr.Support
