import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import PackedMatrixArithmetic

open scoped BigOperators

namespace BidiscBohr.Certificate.KernelMatrix

theorem pack_eq_sum (base : ℤ) (f : ℕ → ℤ) (n start : ℕ) :
    pack base f n start = ∑ j ∈ Finset.range n, base^j * f (start+j) := by
  induction n generalizing start with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, ih, Finset.sum_range_succ']
    simp only [Finset.mul_sum, pow_succ, pow_zero, one_mul, Nat.add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [show start+1+j = start+(j+1) by omega]
    ring

theorem packed_zero_implies_digits_zero (base : ℤ) (hb : 0 < base) (f : ℕ → ℤ)
    (n start : ℕ) (hbound : ∀ k < n, |f (start+k)| < base) (hz : pack base f n start = 0) :
    ∀ k < n, f (start+k) = 0 := by
  induction n generalizing start with
  | zero => simp
  | succ n ih =>
    rw [pack] at hz
    have hd : base ∣ f start := ⟨-pack base f n (start+1), by linarith⟩
    have hhead := Int.eq_zero_of_abs_lt_dvd hd (by simpa using hbound 0 (by omega))
    have htail : pack base f n (start+1) = 0 := by
      rw [hhead, zero_add] at hz
      exact (mul_eq_zero.mp hz).resolve_left hb.ne'
    intro k hk
    cases k with
    | zero => simpa using hhead
    | succ k =>
      have h' : ∀ j < n, |f ((start+1)+j)| < base := by
        intro j hj
        rw [show start+1+j=start+(j+1) by omega]
        apply hbound
        omega
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (start+1) h' htail k (by omega)

end BidiscBohr.Certificate.KernelMatrix
