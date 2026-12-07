import C59a

/-!
# Exact moment estimates for the degree-ten localization

The candidate-radius and degree-ten-certificate data appear only as explicit
rational numbers. The comparison is with a summable geometric sequence for
every term of degree at least 50, not with a finite truncation alone.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Bohr135.Bootstrap
open Finset

def radiusQ : ℚ := 30282528 / 100000000
def baseRadiusQ : ℚ := 4192 / 13843
def certificateQ : ℚ := 140734806867031 / 140737488355328

def weightQ (n : ℕ) : ℚ :=
  radiusQ ^ n - if n ≤ 10 then baseRadiusQ ^ n else 0

noncomputable def momentTerm (p n : ℕ) : ℝ :=
  2 * (n : ℝ) ^ p * Real.sqrt n * (weightQ n : ℝ)

private def upperRoot (n : ℕ) : ℚ :=
  (((n * 10^20).sqrt + 1 : ℕ) : ℚ) / 10^10

private theorem root_certificate : ∀ i : Fin 50, (i.val : ℚ) ≤ (upperRoot i.val)^2 := by
  decide +kernel

private theorem weight_nonneg (n : ℕ) : 0 ≤ weightQ n := by
  unfold weightQ
  split
  · exact sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num [baseRadiusQ])
       (by norm_num [baseRadiusQ, radiusQ]) _)
  · simp only [sub_zero]
    exact pow_nonneg (by norm_num [radiusQ]) _

private theorem root_upper {n : ℕ} (hn : n < 50) : Real.sqrt n ≤ (upperRoot n : ℝ) := by
  have h := root_certificate ⟨n,hn⟩
  have h1 : (n : ℝ) ≤ ((upperRoot n : ℚ) : ℝ)^2 := by exact_mod_cast h
  exact (Real.sqrt_le_left (by unfold upperRoot; positivity)).mpr h1

private def sumQ (p : ℕ) : ℚ :=
  ∑ n ∈ range 50, 2 * (n : ℚ)^p * upperRoot n * weightQ n

private theorem finite_moment_le (p : ℕ) :
    (∑ n ∈ range 50, momentTerm p n) ≤ (sumQ p : ℝ) := by
  unfold sumQ
  rw [Rat.cast_sum]
  apply Finset.sum_le_sum
  intro n hn
  simp only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_natCast]
  unfold momentTerm
  apply mul_le_mul_of_nonneg_right _ (Rat.cast_nonneg.mpr (weight_nonneg n))
  exact mul_le_mul_of_nonneg_left (root_upper (Finset.mem_range.mp hn)) (by positivity)

private def tailQ : ℚ := 2 * 50^3 * radiusQ^50

private lemma term_tail (p : ℕ) (hp : p ≤ 2) (j : ℕ) :
    momentTerm p (j+50) ≤ (tailQ : ℝ) * (1/2 : ℝ)^j := by
  let x : ℝ := j + 50
  let R : ℝ := radiusQ
  have hx : 1 ≤ x := by
    dsimp [x]
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hx0 : 0 ≤ x := by linarith
  have hxN : ((j+50 : ℕ) : ℝ) = x := by simp [x]
  have hr : 0 ≤ R := by norm_num [R,radiusQ]
  have hweight : (weightQ (j+50) : ℝ) = R^(j+50) := by
    have hn : ¬j+50 ≤ 10 := by omega
    simp [weightQ,hn,R]
  have hpoly : x^p * Real.sqrt x ≤ x^3 := by
    have hh := pow_le_pow_right₀ hx hp
    have hs := Real.sqrt_le_self_iff.mpr (Or.inr hx)
    calc
      x^p * Real.sqrt x ≤ x^2 * x := mul_le_mul hh hs (Real.sqrt_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have hbern := one_add_mul_le_pow (R:=ℝ) (a:=1/50) (by norm_num) j
  have hlinear : x ≤ 50*(51/50 : ℝ)^j := by
    dsimp [x]
    norm_num at hbern ⊢
    convert (show (j : ℝ) + 50 ≤ 50*(1+1/50 : ℝ)^j by linarith) using 1 <;> norm_num
  have hcube := pow_le_pow_left₀ hx0 hlinear 3
  have hratio : R*(51/50 : ℝ)^3 ≤ 1/2 := by norm_num [R,radiusQ]
  have hratio' := pow_le_pow_left₀ (by positivity : 0 ≤ R*(51/50 : ℝ)^3) hratio j
  have htail : (tailQ:ℝ) = 2 * 50^3 * R^50 := by norm_num [tailQ,R]
  rw [momentTerm, hweight, hxN, htail]
  calc
    2 * x^p * Real.sqrt x * R^(j+50) ≤ 2 * x^3 * R^(j+50) := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
      linarith
    _ ≤ 2 * (50*(51/50 : ℝ)^j)^3 * R^(j+50) := by gcongr
    _ = 2 * 50^3 * R^50 * (R*(51/50 : ℝ)^3)^j := by
      rw [pow_add, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      rw [Nat.mul_comm j 3]
      ring
    _ ≤ _ := by gcongr

theorem moment_summable (p : ℕ) (hp : p ≤ 2) : Summable (momentTerm p) := by
  apply (summable_nat_add_iff 50).mp
  apply Summable.of_nonneg_of_le _ (term_tail p hp)
    ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)).mul_left _)
  intro j
  unfold momentTerm
  have hw := Rat.cast_nonneg (K:=ℝ) |>.mpr (weight_nonneg (j+50))
  positivity

theorem moment_estimate (p : ℕ) (hp : p ≤ 2) :
    (∑' n, momentTerm p n) ≤ ((sumQ p + 2*tailQ : ℚ) : ℝ) := by
  rw [← (moment_summable p hp).sum_add_tsum_nat_add 50]
  have hs := (summable_nat_add_iff 50).mpr (moment_summable p hp)
  have ht := (hs.tsum_le_tsum (term_tail p hp)
    ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)).mul_left _))
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at ht
  have hf := finite_moment_le p
  push_cast
  norm_num at ht
  linarith

/- The three finite rational comparisons contain no real arithmetic. -/
private theorem numeric0 : certificateQ - 1 + sumQ 0 + 2*tailQ < 404/100000000 := by decide +kernel
private theorem numeric1 : sumQ 1 + 2*tailQ < 227022167/1000000000000 := by decide +kernel
private theorem numeric2 : sumQ 2 + 2*tailQ < 2539361/1000000000 := by decide +kernel

theorem initial_budget :
    (certificateQ:ℝ) - 1 + (∑' n, momentTerm 0 n) < 404/100000000 := by
  have h := moment_estimate 0 (by decide)
  have h' := (Rat.cast_lt (K:=ℝ)).mpr numeric0
  push_cast at h h'
  linarith

theorem interpolation_moment :
    (∑' n, momentTerm 1 n) < 227022167/1000000000000 := by
  apply lt_of_le_of_lt (moment_estimate 1 (by decide))
  have h := (Rat.cast_lt (K:=ℝ)).mpr numeric1
  push_cast at h ⊢
  exact h

theorem coupling :
    (∑' n, momentTerm 2 n) < 2539361/1000000000 := by
  apply lt_of_le_of_lt (moment_estimate 2 (by decide))
  have h := (Rat.cast_lt (K:=ℝ)).mpr numeric2
  push_cast at h ⊢
  exact h

/-- These two hypotheses are the compression inequality from the degree-ten
certificate and the nominal loss bound for the centered two-state family. -/
theorem leakage_from_comparison {t δ : ℝ} (ht : 0 ≤ t)
    (hcomp : t ≤ δ / (2*(414/1000)*(7/2000)*(1+998/1000)))
    (hbudget : δ ≤ 1468731/10000000000000 + t*(∑' n, momentTerm 2 n)) :
    t < 45181/1000000000 := by
  have hm := mul_le_mul_of_nonneg_left (le_of_lt coupling) ht
  norm_num at hcomp hbudget hm ⊢
  linarith

#print axioms coupling
#print axioms leakage_from_comparison
end Bohr135.Bootstrap
