import PeakTangent
import SectorAngles

namespace BidiscBohr.Original
open Bohr135.Sector

theorem angle_from_halfAngle {θ : ℝ} (hθ : θ ∈ angles) :
    2*Real.arctan (halfAngle θ) = θ := by
  let t := θ/2
  have ht1 : -(Real.pi/2) < t := by dsimp [t]; linarith only [Real.pi_pos,hθ.1]
  have ht2 : t < Real.pi/2 := by dsimp [t]; linarith only [Real.pi_pos,hθ.2]
  have hc := Real.cos_pos_of_mem_Ioo ⟨ht1,ht2⟩
  have he : θ = 2*t := by dsimp [t]; ring
  have ht : halfAngle θ = Real.tan t := by
    unfold halfAngle
    rw [he,Real.sin_two_mul,Real.cos_two_mul,Real.tan_eq_sin_div_cos]
    have hp : (1+(2*Real.cos t^2-1))≠0 := by nlinarith only [sq_pos_of_pos hc]
    field_simp [hc.ne',hp]; ring
  rw [ht,Real.arctan_tan ht1 ht2,←he]

private theorem quarter_lower : (8/17:ℝ) ≤ 2*Real.arctan (1/4) := by
  let f (x : ℝ) := 2*Real.arctan x
  have hd (x : ℝ) : HasDerivAt f (2*(1/(1+x^2))) x := (Real.hasDerivAt_arctan x).const_mul 2
  have h := (convex_Icc (0:ℝ) (1/4)).mul_sub_le_image_sub_of_le_deriv (f := f)
    (C:=32/17) (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun x hx => by
      rw [(hd x).deriv,mul_one_div,le_div_iff₀ (by positivity)]
      obtain ⟨h0,h9⟩ := interior_subset hx
      have hsq := pow_le_pow_left₀ h0 h9 2
      nlinarith only [hsq]) 0 (by constructor <;> norm_num) (1/4)
        (by constructor <;> norm_num) (by norm_num)
  norm_num [f] at h ⊢
  linarith only [h]

theorem core_of_parameter {t : ℝ} (ht : t ∈ Set.Icc (11/32:ℝ) (12/32)) :
    2*Real.arctan t ∈ coreAngles := by
  constructor
  · have h := angle_gap_of_halfAngle (u:=1/4) (v:=11/32) (by norm_num) (by norm_num) (by norm_num)
    have hmono := Real.arctan_mono ht.1
    linarith only [h,hmono,quarter_lower]
  · have h := image_sub_le_mul_sub_of_deriv_le Real.differentiable_arctan (C:=1)
      (fun x => by rw [Real.deriv_arctan]; exact (div_le_one (by positivity)).2 (by nlinarith [sq_nonneg x]))
      (x:=0) (y:=t) (show 0≤t by linarith only [ht.1])
    rw [Real.arctan_zero] at h
    linarith only [h,ht.2]

theorem core_of_halfAngle {θ : ℝ} (hθ : θ ∈ angles)
    (ht : halfAngle θ ∈ Set.Icc (11/32:ℝ) (12/32)) : θ ∈ coreAngles := by
  rw [←angle_from_halfAngle hθ]
  exact core_of_parameter ht

#print axioms core_of_parameter
end BidiscBohr.Original
