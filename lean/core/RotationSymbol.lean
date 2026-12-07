import ODEBounds
import Mathlib.Analysis.Complex.RealDeriv
open Polynomial

namespace BidiscBohr
noncomputable def rotationAlpha (j k : ℕ) : ℝ := Real.sqrt (k:ℝ)/Real.sqrt (j:ℝ)
noncomputable def rotationBeta (j k : ℕ) : ℝ := rotationAlpha k j

noncomputable def rotationA (j k : ℕ) (θ : ℝ) : ℂ[X] :=
  C ((Real.cos θ:ℝ):ℂ) + C (((Real.sin θ*rotationAlpha j k:ℝ):ℂ))*C Complex.I*X
noncomputable def rotationB (j k : ℕ) (θ : ℝ) : ℂ[X] :=
  C (((Real.sin θ*rotationBeta j k:ℝ):ℂ))*C Complex.I + C ((Real.cos θ:ℝ):ℂ)*X
noncomputable def rotationP (j k : ℕ) (θ : ℝ) : ℂ[X] := rotationA j k θ ^ j * rotationB j k θ ^ k

noncomputable def linA (c s a : ℝ) (z : ℂ) := (c:ℂ) + ((s*a:ℝ):ℂ)*Complex.I*z
noncomputable def linB (c s b : ℝ) (z : ℂ) := ((s*b:ℝ):ℂ)*Complex.I + (c:ℂ)*z

theorem eval_rotation (j k : ℕ) (θ : ℝ) (z : ℂ) :
    (rotationP j k θ).eval z =
      (linA (Real.cos θ) (Real.sin θ) (rotationAlpha j k) z)^j *
      (linB (Real.cos θ) (Real.sin θ) (rotationBeta j k) z)^k := by
  simp [rotationP,rotationA,rotationB,linA,linB]

theorem rotation_scales (j k : ℕ) (hj : 0<j) (hk : 0<k) :
    (j:ℝ)*(rotationAlpha j k)^2=k ∧
    (k:ℝ)*(rotationBeta j k)^2=j ∧
    (j:ℝ)*rotationAlpha j k = (k:ℝ)*rotationBeta j k := by
  have hj' : (0:ℝ)<j := by exact_mod_cast hj
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hj0 := (Real.sqrt_pos.mpr hj').ne'
  have hk0 := (Real.sqrt_pos.mpr hk').ne'
  dsimp only [rotationAlpha,rotationBeta]
  constructor
  · rw [div_pow,Real.sq_sqrt hj'.le,Real.sq_sqrt hk'.le]
    field_simp
  constructor
  · rw [div_pow,Real.sq_sqrt hj'.le,Real.sq_sqrt hk'.le]
    field_simp
  · field_simp [hj0,hk0]
    ring_nf
    simp [Real.sq_sqrt hj'.le,Real.sq_sqrt hk'.le,mul_comm]

theorem linA_sq (c s a : ℝ) (z : ℂ) (hz : ‖z‖=1) :
    ‖linA c s a z‖^2 = c^2+s^2*a^2-2*c*s*a*z.im := by
  have h : z.re^2+z.im^2=1 := by
    have h := Complex.sq_norm z; rw [hz,Complex.normSq_apply] at h; nlinarith only [h]
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [linA,Complex.mul_re,Complex.mul_im]
  linear_combination s^2*a^2*h

theorem linB_sq (c s b : ℝ) (z : ℂ) (hz : ‖z‖=1) :
    ‖linB c s b z‖^2 = c^2+s^2*b^2+2*c*s*b*z.im := by
  have h : z.re^2+z.im^2=1 := by
    have h := Complex.sq_norm z; rw [hz,Complex.normSq_apply] at h; nlinarith only [h]
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [linB,Complex.mul_re,Complex.mul_im]
  linear_combination c^2*h

theorem rotation_isometry (j k : ℕ) (hj : 0<j) (hk : 0<k) (c s : ℝ)
    (hcs : c^2+s^2=1) (z : ℂ) (hz : ‖z‖=1) :
    (j:ℝ)*‖linA c s (rotationAlpha j k) z‖^2 +
    (k:ℝ)*‖linB c s (rotationBeta j k) z‖^2 = (j:ℝ)+k := by
  obtain ⟨ha,hb,hcross⟩ := rotation_scales j k hj hk
  rw [linA_sq c s _ z hz,linB_sq c s _ z hz]
  linear_combination s^2*ha + s^2*hb - (2*c*s*z.im)*hcross + ((j:ℝ)+k)*hcs

theorem linA_derivative (θ a : ℝ) (z : ℂ) :
    HasDerivAt (fun t => linA (Real.cos t) (Real.sin t) a z)
      (linA (-Real.sin θ) (Real.cos θ) a z) θ := by
  have H := (Real.hasDerivAt_cos θ).ofReal_comp.add
    ((((Real.hasDerivAt_sin θ).ofReal_comp.mul_const (a:ℂ)).mul_const Complex.I).mul_const z)
  convert! H using 1 <;> first | rfl | (ext t; simp [linA]) | simp [linA]

theorem linB_derivative (θ b : ℝ) (z : ℂ) :
    HasDerivAt (fun t => linB (Real.cos t) (Real.sin t) b z)
      (linB (-Real.sin θ) (Real.cos θ) b z) θ := by
  have H := (((Real.hasDerivAt_sin θ).ofReal_comp.mul_const (b:ℂ)).mul_const Complex.I).add
    ((Real.hasDerivAt_cos θ).ofReal_comp.mul_const z)
  convert! H using 1 <;> first | rfl | (ext t; simp [linB]) | simp [linB]

end BidiscBohr
