import AxisData

namespace Bohr135.Axis

def lowerRadius : ℚ := 30282450/100000000
def angleLower (r : Row) : ℚ :=
  lowerRadius^2*(toQ r.lo)*(1-(toQ r.hi)^2)^2/(1+(toQ r.hi)^2)^3

theorem checked_angle : rows.all (fun r => decide (toQ r.angle≤angleLower r)) := by decide +kernel

theorem angle_bound {a b x ρ : ℝ} (ha : 0≤a) (hax : a≤x) (hxb : x≤b)
    (hb : b≤1) (hρ : (lowerRadius:ℝ)≤ρ) :
    (lowerRadius:ℝ)^2*a*(1-b^2)^2/(1+b^2)^3 ≤
    ρ^2 * ((2*x)/(1+x^2)) * (((1-x^2)/(1+x^2))^2) / 2 := by
  have hx := ha.trans hax
  have hxb' : x^2≤b^2 := pow_le_pow_left₀ hx hxb _
  have hden : 0<1+b^2 := by positivity
  have hden' : 0<1+x^2 := by positivity
  have h₀ : 0≤1-b^2 := by nlinarith [sq_nonneg (1-b),mul_nonneg (sub_nonneg.mpr hb) (show 0≤1+b by linarith)]
  have h₁ : 0≤1-x^2 := by linarith
  have hs : 2*a/(1+b^2)≤2*x/(1+x^2) := div_le_div₀ (by positivity) (by linarith) hden' (by linarith)
  have hc : (1-b^2)/(1+b^2)≤(1-x^2)/(1+x^2) :=
    div_le_div₀ h₁ (by linarith) hden' (by linarith)
  have hc2 := pow_le_pow_left₀ (div_nonneg h₀ hden.le) hc 2
  have hrr := pow_le_pow_left₀ (by norm_num [lowerRadius] : (0:ℝ)≤(lowerRadius:ℝ)) hρ 2
  have hprod := mul_le_mul (mul_le_mul hrr hs (by positivity) (sq_nonneg _))
    hc2 (sq_nonneg _) (by positivity)
  calc
    _ = (lowerRadius:ℝ)^2 * (2*a/(1+b^2)) * (((1-b^2)/(1+b^2))^2) / 2 := by field_simp [hden.ne'] <;> ring
    _ ≤ _ := by linarith only [hprod]

/-- The g lower endpoints in all 679 leaves enclose the actual trigonometric
factor throughout each parameter interval and the complete radius range. -/
theorem actual_angle {r : Row} (hr : r∈rows) {x ρ : ℝ}
    (hlo : (toQ r.lo:ℝ)≤x) (hhi : x≤(toQ r.hi:ℝ)) (hbound : (toQ r.hi:ℝ)≤1)
    (hρ : (lowerRadius:ℝ)≤ρ) :
    (toQ r.angle:ℝ) ≤ ρ^2*((2*x)/(1+x^2))*(((1-x^2)/(1+x^2))^2)/2 := by
  have hv := of_decide_eq_true ((List.all_eq_true.mp checked_angle) r hr)
  have h' : (toQ r.angle:ℝ)≤(angleLower r:ℝ) := by exact_mod_cast hv
  apply h'.trans
  unfold angleLower
  push_cast
  apply angle_bound _ hlo hhi hbound hρ
  unfold toQ
  positivity

#print axioms actual_angle
end Bohr135.Axis
