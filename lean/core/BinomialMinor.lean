import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The hypergeometric sign in the coefficient minor

Gauss–Lucas is applied to an auxiliary complex variable. The binomial
sum is a coefficient of a product of two powers of linear polynomials.
A division-free identity proves the required Euler-derivative inequality.
-/

open Polynomial
open scoped Polynomial BigOperators

namespace BidiscBohr

noncomputable def eulerDiscriminant (P : ℝ[X]) (x : ℝ) : ℝ :=
  (x * P.derivative.eval x) ^ 2 -
    P.eval x * (x * P.derivative.eval x + x ^ 2 * P.derivative.derivative.eval x)

theorem eulerDiscriminant_mul (P Q : ℝ[X]) (x : ℝ) :
    eulerDiscriminant (P * Q) x =
      (Q.eval x) ^ 2 * eulerDiscriminant P x +
      (P.eval x) ^ 2 * eulerDiscriminant Q x := by
  simp [eulerDiscriminant, derivative_mul, derivative_add]
  ring

theorem eulerDiscriminant_linear (r x : ℝ) :
    eulerDiscriminant (X - C r) x = x * r := by
  simp [eulerDiscriminant]
  ring

theorem eulerDiscriminant_nonneg_of_roots (P : ℝ[X]) (hp : P.Splits)
    (hr : ∀ r ∈ P.roots, r ≤ 0) {x : ℝ} (hx : x ≤ 0) :
    0 ≤ eulerDiscriminant P x := by
  classical
  have prod_aux (m : Multiset ℝ) (hm : ∀ r ∈ m, r ≤ 0) :
      0 ≤ eulerDiscriminant ((m.map fun r => X - C r).prod) x := by
    induction m using Multiset.induction_on with
    | empty => simp [eulerDiscriminant]
    | cons r m ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, eulerDiscriminant_mul, eulerDiscriminant_linear]
      exact add_nonneg
        (mul_nonneg (sq_nonneg _) (mul_nonneg_of_nonpos_of_nonpos hx (hm r (by simp))))
        (mul_nonneg (sq_nonneg _) (ih (fun z hz => hm z (by simp [hz]))))
  conv => rhs; rw [hp.eq_prod_roots]
  rw [eulerDiscriminant_mul]
  simp [eulerDiscriminant]
  exact mul_nonneg (sq_nonneg _) (prod_aux P.roots hr)

/-- The binomial polynomial T from the denominator expansion. -/
noncomputable def binomialPoly (j k : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (j+1), C ((j.choose i : ℝ) * (k.choose i : ℝ)) * X ^ i

private noncomputable def auxiliary (j k : ℕ) (z : ℂ) : ℂ[X] :=
  (X + 1) ^ k * (X + C z) ^ j

private theorem auxiliary_coeff (j k : ℕ) (z : ℂ) :
    (auxiliary j k z).coeff j = (binomialPoly j k).aeval z := by
  rw [auxiliary, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [binomialPoly, map_sum, map_mul, map_pow, aeval_C, aeval_X,
    coeff_X_add_one_pow, coeff_X_add_C_pow]
  apply Finset.sum_congr rfl
  intro i hi
  have hh : i ≤ j := by simpa using hi
  rw [Nat.sub_sub_self hh, Nat.choose_symm hh]
  push_cast
  ring

private theorem iterated_roots_subset {P : ℂ[X]} {S : Set ℂ} (hc : Convex ℝ S)
    (hp : P.rootSet ℂ ⊆ S) (n : ℕ) :
    ((derivative^[n]) P).rootSet ℂ ⊆ S := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro z hz
    have hn := (Polynomial.mem_rootSet.mp hz).1
    have hpos : 0 < ((derivative^[n]) P).degree :=
      Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero (derivative_ne_zero.mp hn))
    exact (convexHull_min ih hc) (Polynomial.rootSet_derivative_subset_convexHull_rootSet hpos hz)

private theorem auxiliary_iter_ne (j k : ℕ) (z : ℂ) :
    derivative^[j] (auxiliary j k z) ≠ 0 := by
  have h1 : Monic (X + 1 : ℂ[X]) := by simpa using (monic_X_add_C (1 : ℂ))
  have h2 := monic_X_add_C z
  have hm : Monic (auxiliary j k z) := (h1.pow k).mul (h2.pow j)
  have hd : (auxiliary j k z).natDegree = k+j := by
    rw [auxiliary, natDegree_mul ((h1.pow k).ne_zero) ((h2.pow j).ne_zero)]
    rw [show (X + 1 : ℂ[X]) = X + C (1 : ℂ) by simp, natDegree_pow, natDegree_pow, natDegree_X_add_C, natDegree_X_add_C, Nat.mul_one, Nat.mul_one]
  have htop : (auxiliary j k z).coeff (k+j) = 1 := by
    rw [← hd, coeff_natDegree, hm.leadingCoeff]
  intro h
  have he := congrArg (fun P : ℂ[X] => P.coeff k) h
  simp only [coeff_iterate_derivative, htop, coeff_zero, nsmul_eq_mul, mul_one] at he
  exact (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega : j ≤ k+j)).ne') he

private theorem auxiliary_roots_segment (j k : ℕ) (z : ℂ) :
    (auxiliary j k z).rootSet ℂ ⊆ segment ℝ (-z) (-1) := by
  intro w hw
  have h := (Polynomial.mem_rootSet.mp hw).2
  simp only [coe_aeval_eq_eval, auxiliary, eval_mul, eval_pow, eval_add, eval_X, eval_one,
    eval_C, mul_eq_zero] at h
  rcases h with h|h
  · have hh : w + 1 = 0 := by_contra fun hh => pow_ne_zero _ hh h
    have hw' : w = -1 := eq_neg_of_add_eq_zero_left hh
    rw [hw']; exact right_mem_segment ..
  · have hh : w + z = 0 := by_contra fun hh => pow_ne_zero _ hh h
    have hw' : w = -z := eq_neg_of_add_eq_zero_left hh
    rw [hw']; exact left_mem_segment ..

/-- Every complex zero is real and nonpositive. -/
theorem binomialPoly_complex_root (j k : ℕ) {z : ℂ}
    (hz : (binomialPoly j k).aeval z = 0) : z.im = 0 ∧ z.re ≤ 0 := by
  have hz' : (derivative^[j] (auxiliary j k z)).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
    simp [auxiliary_coeff, hz]
  have hmem : (0 : ℂ) ∈ ((derivative^[j]) (auxiliary j k z)).rootSet ℂ :=
    Polynomial.mem_rootSet.mpr ⟨auxiliary_iter_ne j k z, by simpa using hz'⟩
  obtain ⟨a,b,ha,hb,hab,he⟩ :=
    iterated_roots_subset (convex_segment ..) (auxiliary_roots_segment j k z) j hmem
  have hre := congrArg Complex.re he
  have him := congrArg Complex.im he
  simp at hre him
  have ha' : 0 < a := by
    by_contra! hn
    have heq : a = 0 := le_antisymm hn ha
    simp [heq] at hre hab
    linarith
  constructor
  · rcases him with hh|hh
    · exact (ha'.ne' hh).elim
    · simpa using hh
  · by_contra! hp
    nlinarith only [hre, hb, mul_pos ha' hp]

theorem binomialPoly_splits (j k : ℕ) : (binomialPoly j k).Splits := by
  let i := algebraMap ℝ ℂ
  apply Polynomial.Splits.of_splits_map_of_injective (i := i) (RingHom.injective i)
    (IsAlgClosed.splits _)
  intro z hz
  have he : (binomialPoly j k).aeval z = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    exact (Polynomial.mem_roots'.mp hz).2
  have him := (binomialPoly_complex_root j k he).1
  exact ⟨z.re, Complex.ext (by simp [i]) (by simp [i, him])⟩

/-- The analytic Euler discriminant for the actual binomial polynomial. -/
theorem binomialPoly_discriminant_nonneg (j k : ℕ) {x : ℝ} (hx : x ≤ 0) :
    0 ≤ eulerDiscriminant (binomialPoly j k) x := by
  apply eulerDiscriminant_nonneg_of_roots _ (binomialPoly_splits j k) _ hx
  intro r hr
  have he : (binomialPoly j k).eval r = 0 := (Polynomial.mem_roots'.mp hr).2
  have he' : (binomialPoly j k).aeval (r : ℂ) = 0 := by
    change aeval (algebraMap ℝ ℂ r) (binomialPoly j k) = 0
    rw [aeval_algebraMap_apply_eq_algebraMap_eval, he, map_zero]
  exact (binomialPoly_complex_root j k he').2

end BidiscBohr
