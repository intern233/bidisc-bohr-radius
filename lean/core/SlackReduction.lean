import Bootstrap

namespace Bohr135.Bootstrap
open Finset

def cutoff (n : ℕ) : ℚ := if n ≤ 10 then baseRadiusQ^n else 0

theorem weightQ_nonneg (n : ℕ) : 0 ≤ weightQ n := by
  unfold weightQ
  split
  · exact sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num [baseRadiusQ])
        (by norm_num [baseRadiusQ,radiusQ]) _)
  · simp only [sub_zero]
    exact pow_nonneg (by norm_num [radiusQ]) _

theorem split_weight (n : ℕ) : (radiusQ:ℝ)^n = (weightQ n:ℝ) + (cutoff n:ℝ) := by
  change _ = (((radiusQ ^ n - cutoff n : ℚ) : ℝ)) + _
  push_cast
  ring

theorem cutoff_sum (g : ℕ → ℝ) : HasSum (fun n => (cutoff n:ℝ)*g n)
    (∑ n ∈ range 11, (baseRadiusQ:ℝ)^n * g n) := by
  have hh : HasSum (fun n => (cutoff n:ℝ)*g n)
      (∑ n ∈ range 11, (cutoff n:ℝ)*g n) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    have h : ¬ n ≤ 10 := by rw [mem_range] at hn; omega
    simp [cutoff,h]
  convert hh using 1
  apply Finset.sum_congr rfl
  intro n hn
  have h : n ≤ 10 := by rw [mem_range] at hn; omega
  simp [cutoff,h]

theorem winning_slack {g : ℕ → ℝ} (hg : ∀ n, 0≤g n) (hnewman : ∀ n, g n ≤ 2*Real.sqrt n)
    (hw : 1 ≤ ∑' n, (radiusQ:ℝ)^n * g n) :
    (certificateQ:ℝ) - (∑ n ∈ range 11, (baseRadiusQ:ℝ)^n * g n) < 404/100000000 := by
  have hterm (n:ℕ) : (weightQ n:ℝ)*g n ≤ momentTerm 0 n := by
    unfold momentTerm
    simp only [pow_zero,mul_one]
    rw [mul_comm (2 * _)]
    exact mul_le_mul_of_nonneg_left (hnewman n) (Rat.cast_nonneg.mpr (weightQ_nonneg n))
  have hs : Summable (fun n => (weightQ n:ℝ)*g n) := Summable.of_nonneg_of_le
    (fun n => mul_nonneg (Rat.cast_nonneg.mpr (weightQ_nonneg n)) (hg n)) hterm
    (moment_summable 0 (by decide))
  have hsum := hs.hasSum.add (cutoff_sum g)
  have hsplit : (fun n => (weightQ n:ℝ)*g n + (cutoff n:ℝ)*g n) =
       (fun n => (radiusQ:ℝ)^n*g n) := by
    funext n
    rw [split_weight,add_mul]
  rw [hsplit] at hsum
  rw [hsum.tsum_eq] at hw
  have hbound := hs.tsum_le_tsum hterm (moment_summable 0 (by decide))
  linarith only [initial_budget,hw,hbound]

theorem bootstrap_from_layers {g center : ℕ → ℝ} {t δ : ℝ}
    (ht : 0 ≤ t) (hcomp : t ≤ δ/(2*(414/1000)*(7/2000)*(1+998/1000)))
    (hcenter : Summable center)
    (hgap : (certificateQ:ℝ)-1 + (∑' n, center n) ≤ 1468731/10000000000000)
    (hsum : Summable g)
    (hslack : δ ≤ (certificateQ:ℝ)-1 + (∑' n, g n))
    (hlayer : ∀ n, g n ≤ center n + t*momentTerm 2 n) :
    t < 45181/1000000000 := by
  apply leakage_from_comparison ht hcomp
  have hcs := (moment_summable 2 (by decide)).mul_left t
  have hbound := hsum.tsum_le_tsum hlayer (hcenter.add hcs)
  rw [hcenter.tsum_add hcs,tsum_mul_left] at hbound
  linarith

#print axioms winning_slack
#print axioms bootstrap_from_layers
end Bohr135.Bootstrap
