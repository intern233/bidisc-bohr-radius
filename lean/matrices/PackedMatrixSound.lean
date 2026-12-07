import KernelMatrixSound
import PackedPolynomial

open scoped Matrix ComplexOrder MatrixOrder BigOperators

namespace BidiscBohr.Certificate.KernelMatrix

theorem packedTest_sound {n : ℕ} {s β K H : ℤ} {a b r : ℕ → ℕ → ℤ} {c : ℕ → ℤ}
    (hs : 0 < s) (hK : 0 ≤ K) (hH : 0 ≤ H) (hβ : K + (n : ℤ) * H^2 < β)
    (hcert : ∀ i < n, packedTest n s β K H a b r c i = true) :
    (complexify (restrict n a)).PosDef := by
  have parts i (hi : i < n) := hcert i hi
  simp only [packedTest, Bool.and_eq_true, decide_eq_true_eq, allUpTo_spec,
    Int.ofNat_eq_natCast, Int.natCast_natAbs] at parts
  have hsame (i j : ℕ) (hi : i<n) (hj : j<n) : residual n s a b i j = r i j := by
    let f := fun j => s^2 * a i j - r i j - isum (fun k => b i k*b j k) n
    have hfbound (j : ℕ) (hj' : j<n) : |f j| < β := by
      apply lt_of_le_of_lt _ hβ
      dsimp [f]
      apply le_trans (show |(s^2 * a i j - r i j) - isum (fun k => b i k * b j k) n| ≤
          |s^2 * a i j - r i j| + |isum (fun k => b i k * b j k) n| by
        simpa only [sub_zero, zero_sub, abs_neg] using
          (abs_sub_le (s^2 * a i j - r i j) 0 (isum (fun k => b i k * b j k) n)))
      apply add_le_add ((parts i hi).1.1.1 j hj').1
      rw [isum_eq_range]
      apply le_trans (Finset.abs_sum_le_sum_abs ..)
      have hbnd : ∀ k ∈ Finset.range n, |b i k * b j k| ≤ H^2 := by
        intro k hk
        rw [abs_mul, pow_two]
        apply mul_le_mul ((parts i hi).1.1.1 k (Finset.mem_range.mp hk)).2.1
          ((parts j hj').1.1.1 k (Finset.mem_range.mp hk)).2.1 (abs_nonneg _) hH
      simpa using Finset.sum_le_sum hbnd
    have hz : pack β f n 0 = 0 := by
      have hip := (parts i hi).2
      simp only [pack_eq_sum, Nat.zero_add, isum_eq_range] at hip
      have hc (k : ℕ) (hk : k ∈ Finset.range n) :
          c k = ∑ j ∈ Finset.range n, β^j * b j k := by
        simpa only [pack_eq_sum, Nat.zero_add] using (parts k (Finset.mem_range.mp hk)).1.2
      have hip' : (∑ j ∈ Finset.range n, β^j * (s^2 * a i j - r i j)) =
          ∑ k ∈ Finset.range n, b i k * ∑ j ∈ Finset.range n, β^j * b j k := by
        rw [hip]
        exact Finset.sum_congr rfl (fun k hk => by rw [hc k hk])
      have hswap : (∑ j ∈ Finset.range n, β^j * isum (fun k => b i k * b j k) n) =
          ∑ k ∈ Finset.range n, b i k * ∑ j ∈ Finset.range n, β^j * b j k := by
        simp only [isum_eq_range, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k hk
        apply Finset.sum_congr rfl
        intro j hj'
        ring
      calc
        pack β f n 0 = (∑ j ∈ Finset.range n, β^j * (s^2 * a i j - r i j)) -
            ∑ j ∈ Finset.range n, β^j * isum (fun k => b i k * b j k) n := by
          simp only [pack_eq_sum, Nat.zero_add, f, mul_sub, Finset.sum_sub_distrib]
        _ = 0 := sub_eq_zero.mpr (hip'.trans hswap.symm)
    have hβpos : 0 < β := lt_of_le_of_lt (add_nonneg hK (mul_nonneg (by positivity) (sq_nonneg _))) hβ
    have hzero := packed_zero_implies_digits_zero β hβpos f n 0 (by simpa using hfbound) hz j hj
    simp only [Nat.zero_add, f] at hzero
    dsimp [residual]
    linarith only [hzero]
  apply verified_table_posDef hs
  · apply (allUpTo_spec _ _).mpr
    intro i hi
    apply (allUpTo_spec _ _).mpr
    intro j hj
    exact decide_eq_true ((parts i hi).1.1.1 j hj).2.2
  · apply (allUpTo_spec _ _).mpr
    intro i hi
    apply decide_eq_true
    rw [isum_eq_range]
    have h := (parts i hi).1.1.2
    rw [isum_eq_range] at h
    rw [hsame i i hi hi]
    convert h using 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsame i j hi (Finset.mem_range.mp hj)]
    simp only [Int.ofNat_eq_natCast, Int.natCast_natAbs]

end BidiscBohr.Certificate.KernelMatrix
