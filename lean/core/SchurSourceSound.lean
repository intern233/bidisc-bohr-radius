import SchurSourceArithmetic
import SchurWordSound
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.SchurCert.Whole

private theorem digit_extract (b x j : Nat) :
    ((x >>> (b * j)) &&& (bits b - 1)) = ndigit (2 ^ b) x j := by
  rw [bits_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul, ndigit]

theorem aligned_source (a : Word) (bit : Nat) (rn : Nat → Nat)
    (h : sourceRowOK a bit rn = true) (i j : Fin 66) :
    mat a i j = (((rn i / (2 ^ bit) ^ j.val % 2 ^ bit : Nat) : Int) - (2 ^ (bit - 1) : Int)) := by
  have hi := (allUpTo_spec _ _).mp h i.val i.isLt
  have hj := of_decide_eq_true ((allUpTo_spec _ _).mp hi j.val j.isLt)
  rw [digit_extract width, digit_extract bit, bits_eq] at hj
  simpa only [mat, y, ndigit, Nat.cast_pow, Nat.cast_ofNat] using hj

theorem of_coupled (a : Word) (src : Nat → Nat → Int)
    (h : ∀ i : Fin 66, rawCoupled a src i = true) (i j : Fin 66) :
    mat a i j = src i j := by
  have hj := of_decide_eq_true ((allUpTo_spec _ _).mp (h i) j.val j.isLt)
  rw [digit_extract width] at hj
  simpa only [mat, y] using hj

end BidiscBohr.SchurCert.Whole
