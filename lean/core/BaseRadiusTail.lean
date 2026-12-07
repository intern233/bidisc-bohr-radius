import JoinedLocalization
namespace Bohr135.Sector
open Bohr135.Bootstrap Finset

private def upperSqrt (n : ℕ) : ℚ := (((n*10^20).sqrt+1:ℕ):ℚ)/10^10
private def middle : ℚ := ∑ j ∈ range 10, baseRadiusQ^(j+11)*2*upperSqrt (j+11)
private theorem roots : ∀ j : Fin 10, (j.val+11:ℚ)≤upperSqrt (j.val+11)^2 := by decide +kernel
private theorem exact_budget : certificateQ+middle+84*radiusQ^21 < 1 := by decide +kernel

/-- The exact finer tail needed to promote the degree-ten C59 dual at its own
rational radius to the full infinite positive-real majorant. -/
theorem base_radius_from_low_layers (g : ℕ → ℝ) (hn : ∀ n, 0≤g n)
    (hl : ∀ n, g n≤2*Real.sqrt n)
    (h10 : ∑ n ∈ range 11, (baseRadiusQ:ℝ)^n*g n≤(certificateQ:ℝ)) :
    Summable (fun n => (baseRadiusQ:ℝ)^n*g n) ∧ ∑' n, (baseRadiusQ:ℝ)^n*g n<1 := by
  have hr : 0≤(baseRadiusQ:ℝ) := by norm_num [baseRadiusQ]
  have hR : (baseRadiusQ:ℝ)≤(radiusQ:ℝ) := by norm_num [baseRadiusQ,radiusQ]
  have tail (n : ℕ) (h : n≥21) : (baseRadiusQ:ℝ)^n*g n≤2*(n:ℝ)*(radiusQ:ℝ)^n := by
    have hpos : 1≤(n:ℝ) := by exact_mod_cast (by omega : 1≤n)
    have hs : Real.sqrt n≤n := (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
    have hh := mul_le_mul (pow_le_pow_left₀ hr hR n) (hl n) (hn n)
      (pow_nonneg (hr.trans hR) n)
    have hc := mul_le_mul_of_nonneg_left hs (pow_nonneg (hr.trans hR) n)
    linarith only [hh,hc]
  obtain ⟨hs,ht⟩ := linear_tail (fun n => mul_nonneg (pow_nonneg hr n) (hn n)) tail
  have hm : ∑ j ∈ range 10, (baseRadiusQ:ℝ)^(j+11)*g (j+11)≤(middle:ℝ) := by
    unfold middle
    rw [Rat.cast_sum]
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    have hrj := roots ⟨j,hj'⟩
    have hr' : (j:ℝ)+11≤(upperSqrt (j+11):ℝ)^2 := by exact_mod_cast hrj
    have ub : Real.sqrt (j+11:ℕ)≤(upperSqrt (j+11):ℝ) := by
      apply (Real.sqrt_le_left (by unfold upperSqrt; positivity)).mpr
      simpa using hr'
    have h := mul_le_mul_of_nonneg_left (le_trans (hl (j+11))
      (mul_le_mul_of_nonneg_left ub (by norm_num : (0:ℝ)≤2))) (pow_nonneg hr (j+11))
    push_cast
    linarith only [h]
  have hsum : ∑ n ∈ range 21, (baseRadiusQ:ℝ)^n*g n =
      (∑ n ∈ range 11, (baseRadiusQ:ℝ)^n*g n)+(∑ j ∈ range 10, (baseRadiusQ:ℝ)^(j+11)*g (j+11)) := by
    rw [show 21=11+10 by rfl,Finset.sum_range_add]
    simp only [Nat.add_comm 11]
  have hnum := (Rat.cast_lt (K:=ℝ)).mpr exact_budget
  push_cast at hnum
  exact ⟨hs,by linarith only [ht,hsum,h10,hm,hnum]⟩

#print axioms base_radius_from_low_layers
end Bohr135.Sector
