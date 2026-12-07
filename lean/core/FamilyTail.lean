import SeriesTail
import SlackReduction
import FamilyPositive
import NewmanLayer

namespace Bohr135.Bootstrap
open BidiscBohr.Original Optim.BohrRadius.PositiveReal Finset

noncomputable def familyLayer (θ : ℝ) (n : ℕ) : ℝ :=
  (weightQ n:ℝ) * ∑ j ∈ range (n+1), 2*‖coeff θ j (n-j)‖

theorem familyLayer_nonneg (θ : ℝ) (n : ℕ) : 0 ≤ familyLayer θ n := by
  apply mul_nonneg (Rat.cast_nonneg.mpr (weightQ_nonneg n))
  exact sum_nonneg fun _ _ => by positivity

theorem familyLayer_tail (θ : ℝ) (n : ℕ) (hn : 21 ≤ n) :
    familyLayer θ n ≤ 2*(n:ℝ)*(radiusQ:ℝ)^n := by
  have hh := newman_layer (family_normalized θ) (family_positive_germ θ) (n:=n) (by omega)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hh
  have hmass : (∑ j ∈ range (n+1), 2*‖coeff θ j (n-j)‖) ≤ 2*Real.sqrt n := by
    apply le_trans (b := ∑ j ∈ range (n+1), ‖affineCoeff 1 2 (coeff θ) j (n-j)‖) _ hh
    apply Finset.sum_le_sum
    intro j hj
    have hpair : ¬ (j=0 ∧ n-j=0) := by omega
    simp [affineCoeff,hpair]
  have hs := Real.sqrt_le_self_iff.mpr (Or.inr (show (1:ℝ) ≤ n by exact_mod_cast (show 1≤n by omega)))
  have hR : 0 ≤ (radiusQ:ℝ) := by norm_num [radiusQ]
  have hw : (weightQ n:ℝ) = (radiusQ:ℝ)^n := by
    have hn' : ¬ n ≤ 10 := by omega
    simp [weightQ,hn']
  unfold familyLayer
  rw [hw,mul_comm ((radiusQ:ℝ)^n)]
  exact mul_le_mul_of_nonneg_right (hmass.trans (by linarith)) (pow_nonneg hR _)

theorem family_total_tail (θ : ℝ) : Summable (familyLayer θ) ∧
    (∑' n, familyLayer θ n) ≤ ∑ n ∈ range 21, familyLayer θ n + 84*(radiusQ:ℝ)^21 :=
  linear_tail (familyLayer_nonneg θ) (familyLayer_tail θ)

#print axioms family_total_tail
end Bohr135.Bootstrap
