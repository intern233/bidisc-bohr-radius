import ReciprocalMinor
import PairDomination
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! Coefficients of the explicit two-state family and their degree-by-degree
domination by the symmetric model. -/

open scoped BigOperators

namespace BidiscBohr

private theorem reciprocal_step (c : ℝ) (j k : ℕ) :
    reciprocalCoeff c (j+1) (k+1) =
      c*(reciprocalCoeff c j (k+1) + reciprocalCoeff c (j+1) k) - reciprocalCoeff c j k := by
  rw [reciprocalCoeff]

theorem reciprocalCoeff_swap (c : ℝ) (j k : ℕ) :
    reciprocalCoeff c j k = reciprocalCoeff c k j := by
  induction j generalizing k with
  | zero => cases k <;> simp [reciprocalCoeff]
  | succ j ih =>
    induction k with
    | zero => simp [reciprocalCoeff]
    | succ k hk =>
      rw [reciprocal_step c j k, reciprocal_step c k j, ih (k+1), hk, ih k]
      ring

/-- The coefficient of z times the reciprocal denominator. -/
noncomputable def firstShift (c : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | j+1, k => reciprocalCoeff c j k

/-- The coefficient of zw times the reciprocal denominator. -/
noncomputable def doubleShift (c : ℝ) : ℕ → ℕ → ℝ
  | j+1, k+1 => reciprocalCoeff c j k
  | _, _ => 0

private theorem doubleShift_swap (c : ℝ) (j k : ℕ) :
    doubleShift c j k = doubleShift c k j := by
  cases j <;> cases k <;> simp [doubleShift, reciprocalCoeff_swap]

private noncomputable def pairA (c : ℝ) (j k : ℕ) : ℝ :=
  c*(firstShift c j k+firstShift c k j)/2-doubleShift c j k
private noncomputable def pairB (c s : ℝ) (j k : ℕ) : ℝ :=
  s*(firstShift c j k+firstShift c k j)/2
private noncomputable def pairD (c : ℝ) (j k : ℕ) : ℝ :=
  (firstShift c j k-firstShift c k j)/2

private theorem pairD_sq_le (c s : ℝ) (hcs : c^2+s^2=1) (j k : ℕ) :
    (pairD c j k)^2 ≤ (pairA c j k)^2 + (pairB c s j k)^2 := by
  apply skew_sq_le_center_of_minor c s _ _ _ hcs
  cases j with
  | zero =>
    cases k <;> simp [firstShift, doubleShift]
  | succ j =>
    cases k with
    | zero => simp [firstShift, doubleShift]
    | succ k =>
      simp only [firstShift, doubleShift]
      rw [reciprocalCoeff_swap c k (j+1), ← reciprocal_step c j k]
      exact reciprocalCoeff_minor_nonneg c (by nlinarith only [hcs, sq_nonneg s]) j k

/-- Complex coefficient of the polar model in the phase normalization
Y = -sqrt(1-u²-q²). The case u=q=0 is the symmetric model. -/
noncomputable def polarModelCoeff (c s u q : ℝ) (j k : ℕ) : ℂ :=
  ⟨pairA c j k + u * pairD c j k, Real.sqrt (1-u^2-q^2)*pairB c s j k⟩

private theorem polarModelCoeff_norm (c s u q : ℝ) (j k : ℕ) (hd : u^2+q^2≤1) :
    ‖polarModelCoeff c s u q j k‖ =
    Real.sqrt ((pairA c j k + u*pairD c j k)^2 + (1-u^2-q^2)*(pairB c s j k)^2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  congr 1
  dsimp only [polarModelCoeff]
  have h := Real.sq_sqrt (show 0≤1-u^2-q^2 by linarith only [hd])
  linear_combination (pairB c s j k)^2 * h

/-- Actual swapped model coefficients, including both axes, obey the
coefficient-pair inequality for all admissible real parameters. -/
theorem polarModel_pair_domination (c s u q : ℝ) (hcs : c^2+s^2=1) (hd : u^2+q^2≤1)
    (j k : ℕ) :
    ‖polarModelCoeff c s u q j k‖ + ‖polarModelCoeff c s u q k j‖ ≤
      2 * ‖polarModelCoeff c s 0 0 j k‖ := by
  have hA : pairA c k j = pairA c j k := by
    rw [pairA, pairA, doubleShift_swap c k j, add_comm (firstShift c k j)]
  have hB : pairB c s k j = pairB c s j k := by simp only [pairB, add_comm]
  have hD : pairD c k j = -(pairD c j k) := by dsimp only [pairD]; ring
  rw [polarModelCoeff_norm c s u q j k hd, polarModelCoeff_norm c s u q k j hd,
    polarModelCoeff_norm c s 0 0 j k (by norm_num), hA, hB, hD]
  simp only [zero_pow (by decide : 2≠0), sub_zero, zero_mul, add_zero, one_mul, mul_neg]
  exact paired_modulus_domination _ _ _ _ _ (pairD_sq_le c s hcs j k) hd

/-- Every homogeneous layer of the polar model is dominated by the corresponding
symmetric layer. No truncation or numerical parameter sampling is involved. -/
theorem polarModel_layer_domination (c s u q : ℝ) (hcs : c^2+s^2=1) (hd : u^2+q^2≤1)
    (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, ‖polarModelCoeff c s u q p.1 p.2‖ ≤
    ∑ p ∈ Finset.antidiagonal n, ‖polarModelCoeff c s 0 0 p.1 p.2‖ := by
  have h := Finset.sum_le_sum (s := Finset.antidiagonal n)
    (fun p _ => polarModel_pair_domination c s u q hcs hd p.1 p.2)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have hswap := Finset.Nat.sum_antidiagonal_swap (n := n)
    (f := fun p => ‖polarModelCoeff c s u q p.1 p.2‖)
  change (∑ p ∈ Finset.antidiagonal n, ‖polarModelCoeff c s u q p.2 p.1‖) = _ at hswap
  linarith only [h, hswap]

theorem polarModelCoeff_explicit (c s u q : ℝ) (j k : ℕ) :
    polarModelCoeff c s u q j k =
      ⟨(c+u)/2 * firstShift c j k + (c-u)/2 * firstShift c k j - doubleShift c j k,
        Real.sqrt (1-u^2-q^2)*s/2 * (firstShift c j k + firstShift c k j)⟩ := by
  apply Complex.ext <;> dsimp only [polarModelCoeff, pairA, pairB, pairD] <;> ring

end BidiscBohr
