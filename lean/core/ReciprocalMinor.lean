import BinomialMinor

/-! # Adjacent minors of the reciprocal denominator coefficients -/

open Polynomial
open scoped Polynomial BigOperators

namespace BidiscBohr

theorem binomialPoly_coeff (j k i : ℕ) :
    (binomialPoly j k).coeff i = (j.choose i : ℝ) * (k.choose i : ℝ) := by
  classical
  rw [binomialPoly, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hi : i ≤ j
  · simp [hi]
  · have hz := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi)
    simp [hi, hz]

theorem binomialPoly_swap (j k : ℕ) : binomialPoly j k = binomialPoly k j := by
  ext i; simp [binomialPoly_coeff, mul_comm]

private theorem choose_lower (j i : ℕ) :
    ((j+1 : ℕ) : ℝ) * (j.choose i : ℝ) =
      (((j+1 : ℕ) : ℝ) - (i : ℝ)) * ((j+1).choose i : ℝ) := by
  by_cases hi : i ≤ j+1
  · have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_mul_succ_eq j i)
    push_cast [Nat.cast_sub hi] at h ⊢
    linarith only [h]
  · have h := Nat.lt_of_not_ge hi
    simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : j < i)]

noncomputable def eulerOp (P : ℝ[X]) : ℝ[X] := X * P.derivative

theorem eulerOp_coeff (P : ℝ[X]) (i : ℕ) :
    (eulerOp P).coeff i = (i : ℝ) * P.coeff i := by
  cases i with
  | zero => simp [eulerOp]
  | succ i =>
    rw [eulerOp, coeff_X_mul, coeff_derivative]
    push_cast
    ring

theorem binomialPoly_lower_first (j k : ℕ) :
    C ((j+1 : ℕ) : ℝ) * binomialPoly j k =
    C ((j+1 : ℕ) : ℝ) * binomialPoly (j+1) k - eulerOp (binomialPoly (j+1) k) := by
  ext i
  simp only [coeff_sub, coeff_C_mul, binomialPoly_coeff, eulerOp_coeff]
  linear_combination (k.choose i : ℝ) * choose_lower j i

theorem binomialPoly_lower_second (j k : ℕ) :
    C ((k+1 : ℕ) : ℝ) * binomialPoly j k =
    C ((k+1 : ℕ) : ℝ) * binomialPoly j (k+1) - eulerOp (binomialPoly j (k+1)) := by
  simpa only [binomialPoly_swap k j, binomialPoly_swap (k+1) j] using
    binomialPoly_lower_first k j

theorem binomialPoly_lower_both (j k : ℕ) :
    let J : ℝ := j+1
    let K : ℝ := k+1
    let P := binomialPoly (j+1) (k+1)
    C (J*K) * binomialPoly j k =
      C (J*K) * P - C (J+K) * eulerOp P + eulerOp (eulerOp P) := by
  dsimp only
  ext i
  simp only [coeff_sub, coeff_add, coeff_C_mul, binomialPoly_coeff, eulerOp_coeff]
  have h1 := choose_lower j i
  have h2 := choose_lower k i
  push_cast at h1 h2
  linear_combination ((k+1 : ℝ) * (k.choose i : ℝ)) * h1 +
    (((j : ℝ)+1 - i) * ((j+1).choose i : ℝ)) * h2

private theorem eulerDiscriminant_eval (P : ℝ[X]) (x : ℝ) :
    ((eulerOp P).eval x)^2 - P.eval x * (eulerOp (eulerOp P)).eval x =
      eulerDiscriminant P x := by
  simp only [eulerOp, eulerDiscriminant, derivative_mul, derivative_X, eval_mul, eval_add, eval_X, eval_one]
  ring

/-- Adjacent binomial coefficient polynomials have nonnegative contiguous minor
at every nonpositive real argument. -/
theorem binomial_adjacent_minor_nonneg (j k : ℕ) {x : ℝ} (hx : x ≤ 0) :
    0 ≤ (binomialPoly j (k+1)).eval x * (binomialPoly (j+1) k).eval x -
      (binomialPoly j k).eval x * (binomialPoly (j+1) (k+1)).eval x := by
  have h1 := congrArg (Polynomial.eval x) (binomialPoly_lower_first j (k+1))
  have h2 := congrArg (Polynomial.eval x) (binomialPoly_lower_second (j+1) k)
  have h3 := congrArg (Polynomial.eval x) (binomialPoly_lower_both j k)
  simp only [eval_mul, eval_C, eval_sub, eval_add, Nat.cast_add, Nat.cast_one] at h1 h2 h3
  let J : ℝ := j+1
  let K : ℝ := k+1
  let P := binomialPoly (j+1) (k+1)
  have hid :
      (J*K) * ((binomialPoly j (k+1)).eval x * (binomialPoly (j+1) k).eval x -
      (binomialPoly j k).eval x * P.eval x) = eulerDiscriminant P x := by
    rw [← eulerDiscriminant_eval]
    change J * (binomialPoly j (k+1)).eval x = J * P.eval x - (eulerOp P).eval x at h1
    change K * (binomialPoly (j+1) k).eval x = K * P.eval x - (eulerOp P).eval x at h2
    change J*K * (binomialPoly j k).eval x =
      J*K * P.eval x - (J+K) * (eulerOp P).eval x + (eulerOp (eulerOp P)).eval x at h3
    linear_combination K * (binomialPoly (j+1) k).eval x * h1 +
      (J * P.eval x - (eulerOp P).eval x) * h2 - P.eval x * h3
  have hpos : 0 < J*K := mul_pos (by dsimp [J]; positivity) (by dsimp [K]; positivity)
  exact nonneg_of_mul_nonneg_right (hid ▸ binomialPoly_discriminant_nonneg (j+1) (k+1) hx) hpos

theorem binomialPoly_zero (k : ℕ) : binomialPoly 0 k = 1 := by
  simp [binomialPoly]

theorem binomialPoly_step (j k : ℕ) :
    binomialPoly (j+1) (k+1) =
      binomialPoly j (k+1) + binomialPoly (j+1) k - binomialPoly j k + X * binomialPoly j k := by
  ext i
  cases i with
  | zero =>
    simp [binomialPoly_coeff]
  | succ i =>
    simp only [coeff_add, coeff_sub, coeff_X_mul, binomialPoly_coeff, Nat.choose_succ_succ,
      Nat.cast_add]
    ring

/-- Coefficients of the formal inverse of 1-c*z-c*w+z*w, characterized by
the coefficient recurrence and the two geometric-series axes. -/
noncomputable def reciprocalCoeff (c : ℝ) : ℕ → ℕ → ℝ
  | 0, k => c^k
  | j+1, 0 => c^(j+1)
  | j+1, k+1 => c * (reciprocalCoeff c j (k+1) + reciprocalCoeff c (j+1) k)
      - reciprocalCoeff c j k
termination_by j k => (j,k)

private theorem power_right (c : ℝ) (j k : ℕ) : c^(j+(k+1)) = c^(j+k)*c := by
  rw [← Nat.add_assoc, pow_succ]
private theorem power_left (c : ℝ) (j k : ℕ) : c^((j+1)+k) = c^(j+k)*c := by
  rw [show (j+1)+k = (j+k)+1 by omega, pow_succ]
private theorem power_both (c : ℝ) (j k : ℕ) : c^((j+1)+(k+1)) = c^(j+k)*c^2 := by
  rw [show (j+1)+(k+1) = (j+k)+2 by omega, pow_add]

theorem reciprocalCoeff_binomial (c x : ℝ) (hx : c^2*x = c^2-1) (j k : ℕ) :
    reciprocalCoeff c j k = c^(j+k) * (binomialPoly j k).eval x := by
  induction j generalizing k with
  | zero => simp [reciprocalCoeff, binomialPoly_zero]
  | succ j ih =>
    induction k with
    | zero => rw [reciprocalCoeff, binomialPoly_swap _ 0, binomialPoly_zero]; simp
    | succ k hk =>
      rw [reciprocalCoeff, ih (k+1), hk, ih k, binomialPoly_step j k]
      simp only [eval_add, eval_sub, eval_mul, eval_X]
      rw [power_right c j k, power_left c j k, power_both c j k]
      linear_combination -(c^(j+k)) * (binomialPoly j k).eval x * hx

theorem reciprocalCoeff_zero (j k : ℕ) :
    reciprocalCoeff 0 j k = if j=k then (-1:ℝ)^j else 0 := by
  induction j generalizing k with
  | zero =>
    cases k <;> simp [reciprocalCoeff]
  | succ j ih =>
    cases k with
    | zero => simp [reciprocalCoeff]
    | succ k =>
      rw [reciprocalCoeff, ih k]
      by_cases hh : j=k <;> simp [hh, pow_succ]

/-- All interior adjacent minors are nonnegative for the entire real parameter
range c² ≤ 1. The indices start at zero, so this includes the first mixed
coefficient and all off-diagonal boundary rows. -/
theorem reciprocalCoeff_minor_nonneg (c : ℝ) (hc : c^2 ≤ 1) (j k : ℕ) :
    0 ≤ reciprocalCoeff c j (k+1) * reciprocalCoeff c (j+1) k -
      reciprocalCoeff c j k * reciprocalCoeff c (j+1) (k+1) := by
  by_cases hzero : c=0
  · subst c
    simp only [reciprocalCoeff_zero, Nat.add_right_cancel_iff]
    by_cases heq : j=k
    · subst k
      simp [pow_succ]
      exact mul_self_nonneg _
    · split_ifs <;> first | positivity | omega | simp_all
  · let x := (c^2-1)/c^2
    have xle : x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) (sq_nonneg c)
    have hx : c^2*x = c^2-1 := by
      dsimp [x]
      rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ hzero)]
    have ht := binomial_adjacent_minor_nonneg j k xle
    have his := mul_nonneg (sq_nonneg (c^(j+k)*c)) ht
    rw [reciprocalCoeff_binomial c x hx j (k+1), reciprocalCoeff_binomial c x hx (j+1) k,
      reciprocalCoeff_binomial c x hx j k, reciprocalCoeff_binomial c x hx (j+1) (k+1),
      power_right, power_left, power_both]
    calc
      0 ≤ _ := his
      _ = _ := by ring

end BidiscBohr
