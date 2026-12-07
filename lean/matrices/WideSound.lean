import PackedMatrixSound
import WideArithmetic
open scoped BigOperators ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.KernelMatrix

theorem pack_digits_aux (β z : ℕ) (o : ℤ) (n j : ℕ) :
    pack (β : ℤ) (fun k => ((z/β^k % β : ℕ) : ℤ)-o) n j =
      (((z/β^j)%β^n : ℕ) : ℤ) - o * geo β n := by
  induction n generalizing j with
  | zero => simp [pack, geo]
  | succ n ih =>
    rw [pack, ih, geo]
    simp only [pow_succ, ← Nat.div_div_eq_div_mul]
    rw [mul_comm (β^n) β, Nat.mod_mul]
    push_cast
    ring

theorem pack_digit (w n : ℕ) (o : ℤ) (z : ℕ) :
    pack (2^w) (digit w o z) n 0 = unpacked w n o z := by
  have h := pack_digits_aux (2^w) z o n 0
  change pack (2^w) (fun k => ((z >>> (w*k)) % (2^w) : Nat) - o) n 0 = _
  simpa only [unpacked, Nat.shiftRight_eq_div_pow, ← pow_mul, Nat.cast_pow,
    Nat.cast_ofNat, pow_zero, Nat.div_one, Int.ofNat_eq_natCast] using h

theorem wideCheck_sound {n w : ℕ} {s K H ao bo ro : ℤ} {a b r : ℕ → ℕ}
    (hs : 0 < s) (hK : 0 ≤ K) (hH : 0 ≤ H) (hβ : K + (n : ℤ) * H^2 < 2^w)
    (h : ∀ i < n, wideCheck n w s K H ao bo ro a b r i = true) :
    (complexify (restrict n (fun i j => digit w ao (a i) j))).PosDef := by
  let A := fun i j => digit w ao (a i) j
  let B := fun i j => digit w bo (b j) i
  let R := fun i j => digit w ro (r i) j
  let C := fun i => unpacked w n bo (b i)
  apply packedTest_sound (a:=A) (b:=B) (r:=R) (c:=C) hs hK hH hβ
  intro i hi
  have hc := h i hi
  simp only [wideCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  simp only [packedTest, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨hc.1.1, hc.1.2⟩, (pack_digit w n bo (b i)).symm⟩, ?_⟩
  have linear : pack ((2:ℤ)^w) (fun j => s^2 * A i j - R i j) n 0 =
      s^2 * pack ((2:ℤ)^w) (A i) n 0 - pack ((2:ℤ)^w) (R i) n 0 := by
    simp only [pack_eq_sum, Nat.zero_add, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [linear]
  exact (by simpa only [A, R, C, pack_digit] using hc.2)

end BidiscBohr.Certificate.KernelMatrix
