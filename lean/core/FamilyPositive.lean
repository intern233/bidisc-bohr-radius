import OriginalTarget
import PositiveRealReduction
import Mathlib.Tactic.LinearCombination

/-! Positivity of the entire one-parameter family and its genuine Bohr upper-cut property. -/
noncomputable section
namespace BidiscBohr.Original
open Optim.BohrRadius
open scoped ComplexConjugate

private def den (θ : ℝ) (p : ℂ × ℂ) : ℂ :=
  1 - (Real.cos θ : ℂ) * (p.1+p.2) + p.1*p.2
private def num (θ : ℝ) (p : ℂ × ℂ) : ℂ :=
  1 + (Real.sin θ : ℂ)*Complex.I*(p.1+p.2) - p.1*p.2

private theorem energy (θ : ℝ) (z w : ℂ) :
    2 * (num θ (z,w) * conj (den θ (z,w))).re =
      (1 - ‖z‖^2) * ‖w - phase θ‖^2 + (1 - ‖w‖^2) * ‖z - phase θ‖^2 := by
  simp only [num, den, phase, Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im]
  linear_combination (z.re^2 + z.im^2 + w.re^2 + w.im^2 - 2) * (Real.cos_sq_add_sin_sq θ)

private theorem energy_pos (θ : ℝ) (p : ℂ × ℂ) (hp : p ∈ unitBidisc) :
    0 < (num θ p * conj (den θ p)).re := by
  obtain ⟨z,w⟩ := p
  obtain ⟨hz, hw⟩ := hp
  have hd {u : ℂ} (hu : ‖u‖ < 1) : 0 < ‖u-phase θ‖^2 := by
    apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    intro h
    rw [sub_eq_zero.mp h,norm_phase] at hu
    exact (lt_irrefl _ hu)
  have hr {u : ℂ} (hu : ‖u‖ < 1) : 0 < 1-‖u‖^2 := by
    nlinarith [mul_pos (sub_pos.mpr hu) (show 0 < 1+‖u‖ by linarith [norm_nonneg u])]
  have h := add_pos (mul_pos (hr hz) (hd hw)) (mul_pos (hr hw) (hd hz))
  linarith [energy θ z w]

private theorem den_ne (θ : ℝ) (p : ℂ × ℂ) (hp : p ∈ unitBidisc) : den θ p ≠ 0 := by
  intro h
  simpa [h] using energy_pos θ p hp

private theorem family_eq (θ : ℝ) (p : ℂ × ℂ) (hp : p ∈ unitBidisc) :
    1 + 2 * hTheta θ p = num θ p / den θ p := by
  have hn := den_ne θ p hp
  unfold hTheta
  change 1 + 2 * ((_ - _) / den θ p) = _
  field_simp [hn]
  unfold num den phase
  ring

theorem family_normalized (θ : ℝ) :
    PositiveReal.Normalized (fun p => 1 + 2*hTheta θ p) := by
  refine ⟨?_, by simp [hTheta], ?_⟩
  · have hsum : AnalyticOn ℂ (fun p : ℂ × ℂ => p.1+p.2) unitBidisc :=
      analyticOn_fst.add analyticOn_snd
    have hprod : AnalyticOn ℂ (fun p : ℂ × ℂ => p.1*p.2) unitBidisc :=
      analyticOn_fst.mul analyticOn_snd
    have hn : AnalyticOn ℂ (num θ) unitBidisc :=
      (analyticOn_const.add (analyticOn_const.mul hsum)).sub hprod
    have hd : AnalyticOn ℂ (den θ) unitBidisc :=
      (analyticOn_const.sub (analyticOn_const.mul hsum)).add hprod
    exact (hn.div hd (den_ne θ)).congr (fun p hp => family_eq θ p hp)
  · intro p hp
    change 0 ≤ (1 + 2 * hTheta θ p).re
    rw [family_eq θ p hp, Complex.div_re, ← add_div]
    apply div_nonneg _ (Complex.normSq_nonneg _)
    have h := (energy_pos θ p hp).le
    simpa [Complex.mul_re] using h

theorem family_positive_germ (θ : ℝ) :
    HasBidiscCoefficients (fun p => 1 + 2*hTheta θ p) (PositiveReal.affineCoeff 1 2 (coeff θ)) :=
  PositiveReal.affine_coefficients (coeff_germ θ) 1 2

theorem phi_le_one_of_admissible {r : ℝ} (hr : 0 ≤ r) (ha : IsBohrAdmissible r) (θ : ℝ) :
    phi r θ ≤ 1 := by
  let b := PositiveReal.withoutConstant (PositiveReal.affineCoeff 1 2 (coeff θ))
  have hrect : ∀ N, finiteMajorant b r N ≤ 1 :=
    (PositiveReal.admissible_iff_positiveReal r).mp ha _ _ (family_normalized θ)
      (family_positive_germ θ)
  have hb (j k : ℕ) : b j k = 2 * coeff θ j k := by
    by_cases h : j=0 ∧ k=0
    · obtain ⟨rfl,rfl⟩ := h
      simp [b,PositiveReal.withoutConstant, coeff_zero]
    · simp [b,PositiveReal.withoutConstant,PositiveReal.affineCoeff,h]
  have hw (i : ℕ × ℕ) : weight b r i = 2 * weight (coeff θ) r i := by
    simp [weight, hb, mul_assoc]
  have h := ((rectangles_iff_series b hr).mp hrect).2
  simp_rw [hw] at h
  simpa [phi,tsum_mul_left] using h

theorem family_le_one_of_admissible {r : ℝ} (hr : 0 ≤ r) (ha : IsBohrAdmissible r) :
    familyMaximum r ≤ 1 := by
  apply csSup_le
  · exact ⟨phi r 0,0,⟨le_rfl,by positivity⟩,rfl⟩
  · rintro _ ⟨θ,_,rfl⟩
    exact phi_le_one_of_admissible hr ha θ

theorem cayley_violation : CayleyViolation := by
  intro r hr h
  apply (violated_iff r).2
  intro hadm
  exact (not_le_of_gt h) (family_le_one_of_admissible hr.1.le hadm)

#print axioms family_normalized
#print axioms cayley_violation
end BidiscBohr.Original
