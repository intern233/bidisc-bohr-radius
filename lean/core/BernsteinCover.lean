import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Elementwise finite arithmetic for homogeneous Bernstein certificates.
The weights need only be nonnegative; their sum need not be one. -/
open scoped BigOperators
namespace BidiscBohr.Bernstein

theorem weighted_control {ι κ : Type*} (is : Finset ι) (ks : Finset κ)
    (w : ι → ℝ) (β d : κ → ℝ) (value : ι → κ → ℂ) (cap : ℝ)
    (hw : ∀ i ∈ is, 0 ≤ w i) (hβ : ∀ k ∈ ks, 0 ≤ β k)
    (hcap : ∀ k ∈ ks, ∑ i ∈ is, w i * ‖value i k‖ ≤ cap * d k) :
    ∑ i ∈ is, w i * ‖∑ k ∈ ks, (β k : ℂ) * value i k‖ ≤
      cap * ∑ k ∈ ks, β k * d k := by
  calc
    _ ≤ ∑ i ∈ is, w i * ∑ k ∈ ks, β k * ‖value i k‖ := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hw i hi)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k hk => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hβ k hk)]))
    _ = ∑ k ∈ ks, β k * ∑ i ∈ is, w i * ‖value i k‖ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ ∑ k ∈ ks, β k * (cap * d k) := by
      exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hcap k hk) (hβ k hk)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring

theorem weighted_control_div {ι κ : Type*} (is : Finset ι) (ks : Finset κ)
    (w : ι → ℝ) (β d : κ → ℝ) (value : ι → κ → ℂ) (cap : ℝ)
    (hw : ∀ i ∈ is, 0 ≤ w i) (hβ : ∀ k ∈ ks, 0 ≤ β k)
    (hcap : ∀ k ∈ ks, ∑ i ∈ is, w i * ‖value i k‖ ≤ cap * d k)
    (hd : 0 < ∑ k ∈ ks, β k * d k) :
    (∑ i ∈ is, w i * ‖∑ k ∈ ks, (β k : ℂ) * value i k‖) /
      (∑ k ∈ ks, β k * d k) ≤ cap :=
  (div_le_iff₀ hd).2 (weighted_control is ks w β d value cap hw hβ hcap)

section Homogeneous
variable {R : Type*} [CommSemiring R]

def evalH (n : ℕ) (p : ℕ → R) (u v : R) : R :=
  ∑ j ∈ Finset.range (n+1), p j * u^(n-j) * v^j

def conv (m n : ℕ) (p q : ℕ → R) (k : ℕ) : R :=
  ∑ i ∈ Finset.range (m+1), if i≤k ∧ k-i≤n then p i*q (k-i) else 0

theorem evalH_mul (m n : ℕ) (p q : ℕ → R) (u v : R) :
    evalH (m+n) (conv m n p q) u v = evalH m p u v * evalH n q u v := by
  classical
  unfold evalH conv
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have him : i ≤ m := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
  simp only [ite_mul, zero_mul, ← Finset.sum_filter]
  symm
  apply Finset.sum_bij' (fun j _ => i+j) (fun k _ => k-i)
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    simp only [Finset.mem_range]
    omega
  · intro j hj
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    have hsub : m+n-(i+j) = (m-i)+(n-j) := by omega
    simp only [Nat.add_sub_cancel_left, hsub, pow_add]
    ring

theorem evalH_add (n : ℕ) (p q : ℕ → R) (u v : R) :
    evalH n (fun j => p j + q j) u v = evalH n p u v + evalH n q u v := by
  simp only [evalH, add_mul, Finset.sum_add_distrib]

end Homogeneous

theorem evalH_sub {R : Type*} [CommRing R] (n : ℕ)
    (p q : ℕ → R) (u v : R) :
    evalH n (fun j => p j - q j) u v = evalH n p u v - evalH n q u v := by
  simp only [evalH, sub_mul, Finset.sum_sub_distrib]

theorem evalH_int_conv (m n : ℕ) (p q : ℕ → ℤ) (u v : ℝ) :
    evalH (m+n) (fun j => ((conv m n p q j : ℤ) : ℝ)) u v =
    evalH m (fun j => (p j : ℝ)) u v * evalH n (fun j => (q j : ℝ)) u v := by
  rw [← evalH_mul]
  congr 1
  funext j
  simp only [conv, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  split_ifs <;> simp

theorem evalH_int_add (n : ℕ) (p q : ℕ → ℤ) (u v : ℝ) :
    evalH n (fun j => ((p j + q j : ℤ) : ℝ)) u v =
      evalH n (fun j => (p j : ℝ)) u v + evalH n (fun j => (q j : ℝ)) u v := by
  simp only [Int.cast_add, evalH_add]

theorem evalH_int_sub (n : ℕ) (p q : ℕ → ℤ) (u v : ℝ) :
    evalH n (fun j => ((p j - q j : ℤ) : ℝ)) u v =
      evalH n (fun j => (p j : ℝ)) u v - evalH n (fun j => (q j : ℝ)) u v := by
  simp only [Int.cast_sub, evalH_sub]
end BidiscBohr.Bernstein
#print axioms BidiscBohr.Bernstein.weighted_control
#print axioms BidiscBohr.Bernstein.evalH_mul
