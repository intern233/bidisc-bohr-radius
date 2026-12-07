import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic.Linarith

namespace BidiscBohr.Certificate.KernelMatrix

def repeatedDigit (β h : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => h + β * repeatedDigit β h n

theorem repeatedDigit_at {β h n : ℕ} (hh : h < β) {i : ℕ} (hi : i < n) :
    (repeatedDigit β h n / β^i) % β = h := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simp [repeatedDigit, Nat.add_mod, Nat.mod_eq_of_lt hh]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      rw [repeatedDigit, Nat.add_mul_div_left _ _ (by omega : 0 < β), Nat.div_eq_of_lt hh, zero_add]
      exact ih (by omega)

theorem masked_digit_le {w h n j z : ℕ} (hd : h < 2^w) (hj : j < n)
    (hc : z &&& repeatedDigit (2^w) h n = z) : ((z >>> (w*j)) % 2^w) ≤ h := by
  have he := congrArg (fun v : ℕ => (v >>> (w*j)) % 2^w) hc
  simp only [Nat.shiftRight_and_distrib, Nat.and_mod_two_pow] at he
  have hm : (repeatedDigit (2^w) h n >>> (w*j)) % 2^w = h := by
    rw [Nat.shiftRight_eq_div_pow, pow_mul]
    exact repeatedDigit_at hd hj
  rw [hm] at he
  exact he ▸ Nat.and_le_right

end BidiscBohr.Certificate.KernelMatrix
