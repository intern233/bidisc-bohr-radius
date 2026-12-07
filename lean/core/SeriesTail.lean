import Bootstrap

namespace Bohr135.Bootstrap

theorem linear_tail {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (he : ∀ n ≥ 21, a n ≤ 2*(n:ℝ)*(radiusQ:ℝ)^n) :
    Summable a ∧ (∑' n, a n) ≤ ∑ n ∈ Finset.range 21, a n + 84*(radiusQ:ℝ)^21 := by
  let R : ℝ := radiusQ
  have hR : 0 ≤ R := by norm_num [R,radiusQ]
  have hstep (n : ℕ) (hn : 21 ≤ n) :
      2*((n:ℝ)+1)*R^(n+1) ≤ 2*(n:ℝ)*R^n*(1/2) := by
    have hr : 2*((n:ℝ)+1)*R ≤ (n:ℝ) := by
      have hn' : (21:ℝ) ≤ n := by exact_mod_cast hn
      norm_num [R,radiusQ]
      linarith
    have hm := mul_le_mul_of_nonneg_right hr (pow_nonneg hR n)
    rw [pow_succ]
    linarith only [hm]
  have hpoly (j : ℕ) : 2*((j+21:ℕ):ℝ)*R^(j+21) ≤ (42*R^21)*(1/2:ℝ)^j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      have hj : j.succ + 21 = (j+21)+1 := by omega
      rw [hj, Nat.cast_add, Nat.cast_one, pow_succ (1/2:ℝ), ← mul_assoc (42*R^21)]
      exact (hstep (j+21) (by omega)).trans
        (mul_le_mul_of_nonneg_right ih (by norm_num : 0 ≤ (1/2:ℝ)))
  have hj (j : ℕ) : a (j+21) ≤ (42*R^21)*(1/2 : ℝ)^j := (he _ (by omega)).trans (hpoly j)
  have hgeom := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
    (by norm_num)).mul_left (42*R^21)
  have shifted := Summable.of_nonneg_of_le (fun j => ha (j+21)) hj hgeom
  have hall := (summable_nat_add_iff 21).mp shifted
  refine ⟨hall, ?_⟩
  have htail := shifted.tsum_le_tsum hj hgeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at htail
  rw [← hall.sum_add_tsum_nat_add 21]
  norm_num at htail
  dsimp [R] at htail
  linarith

#print axioms linear_tail
end Bohr135.Bootstrap
