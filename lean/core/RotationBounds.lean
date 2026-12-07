import RotationAMGM
import RotationSymbol
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
open Polynomial

namespace BidiscBohr

theorem norm_coeff_le_of_eval_le (p : ℂ[X]) (M : ℝ) (hM : 0≤M)
    (hp : ∀ z : ℂ, ‖z‖=1 → ‖p.eval z‖≤M) (k : ℕ) : ‖p.coeff k‖≤M := by
  have hs : ∑ i ∈ p.support, ‖p.coeff i‖^2 ≤ M^2 := by
    rw [Polynomial.sum_sq_norm_coeff_eq_circleAverage]
    apply Real.circleAverage_mono_on_of_le_circle
    · exact ((p.continuous.norm.pow 2).continuousOn).circleIntegrable (by norm_num)
    · intro ζ hζ
      have hz : ‖ζ‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using hζ
      exact pow_le_pow_left₀ (norm_nonneg _) (hp ζ hz) 2
  by_cases hk : k ∈ p.support
  · exact le_of_sq_le_sq ((Finset.single_le_sum (f := fun i => ‖p.coeff i‖^2)
      (fun i _ => sq_nonneg _) hk).trans hs) hM
  · simpa [Polynomial.notMem_support_iff.mp hk] using hM

theorem rotation_coeff_norm (j k : ℕ) (hj : 0<j) (hk : 0<k) (θ : ℝ) (m : ℕ) :
    ‖(rotationP j k θ).coeff m‖≤1 := by
  apply norm_coeff_le_of_eval_le _ 1 (by norm_num) _ m
  intro z hz
  rw [eval_rotation]
  exact rotation_point_norm j k _ _ (rotation_isometry j k hj hk _ _ (Real.cos_sq_add_sin_sq _) z hz)

private theorem rotation_eval_derivative (j k : ℕ) (z : ℂ) (hz : ‖z‖=1) (θ : ℝ) :
    ∃ d : ℂ, HasDerivAt (fun t => (rotationP (j+1) (k+1) t).eval z) d θ ∧
      ‖d‖≤(j:ℝ)+k+2 := by
  let a := rotationAlpha (j+1) (k+1)
  let b := rotationBeta (j+1) (k+1)
  let A := linA (Real.cos θ) (Real.sin θ) a z
  let B := linB (Real.cos θ) (Real.sin θ) b z
  let U := linA (-Real.sin θ) (Real.cos θ) a z
  let V := linB (-Real.sin θ) (Real.cos θ) b z
  refine ⟨((j:ℂ)+1)*A^j*U*B^(k+1)+((k:ℂ)+1)*A^(j+1)*B^k*V,?_,?_⟩
  · have ha := linA_derivative θ a z
    have hb := linB_derivative θ b z
    convert! ((ha.pow (j+1)).mul (hb.pow (k+1))) using 1
    · funext t; rw [eval_rotation] <;> rfl
    · dsimp only [A,B,U,V,Pi.pow_apply]
      push_cast
      ring
  · apply rotation_point_derivative
    · have h := rotation_isometry (j+1) (k+1) (by omega) (by omega)
        _ _ (Real.cos_sq_add_sin_sq θ) z hz
      push_cast at h; convert! h using 1 <;> ring
    · have hh : (-Real.sin θ)^2+(Real.cos θ)^2=1 := by rw [neg_sq,Real.sin_sq_add_cos_sq]
      have h := rotation_isometry (j+1) (k+1) (by omega) (by omega) _ _ hh z hz
      push_cast at h; convert! h using 1 <;> ring

theorem rotation_coeff_lipschitz (j k : ℕ) (hj : 0<j) (hk : 0<k) (θ φ : ℝ) (m : ℕ) :
    ‖(rotationP j k θ).coeff m-(rotationP j k φ).coeff m‖≤((j:ℝ)+k)*|θ-φ| := by
  rw [←Polynomial.coeff_sub]
  apply norm_coeff_le_of_eval_le _ _ (by positivity) _ m
  intro z hz
  cases j with
  | zero => omega
  | succ j =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Polynomial.eval_sub]
      choose d hd hd' using rotation_eval_derivative j k z hz
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t (_ : t∈(Set.univ : Set ℝ)) => (hd t).hasDerivWithinAt)
        (fun t _ => hd' t) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
        (Set.mem_univ φ) (Set.mem_univ θ)
      rw [Real.norm_eq_abs] at h
      push_cast
      convert! h using 1 <;> ring

theorem two_arctan_lipschitz (t u : ℝ) :
    |2*Real.arctan t-2*Real.arctan u| ≤ 2*|t-u| := by
  have hd (x : ℝ) : ‖1/(1+x^2)‖≤1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    nlinarith only [sq_nonneg x]
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x (_ : x∈(Set.univ : Set ℝ)) => (Real.hasDerivAt_arctan x).hasDerivWithinAt)
    (fun x _ => hd x) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (Set.mem_univ u) (Set.mem_univ t)
  simp only [one_mul,Real.norm_eq_abs] at hm
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

theorem rotation_coeff_halfAngle (j k : ℕ) (hj : 0<j) (hk : 0<k) (t u : ℝ) (m : ℕ) :
    ‖(rotationP j k (2*Real.arctan t)).coeff m -
      (rotationP j k (2*Real.arctan u)).coeff m‖ ≤ 2*((j:ℝ)+k)*|t-u| := by
  have h := (rotation_coeff_lipschitz j k hj hk _ _ m).trans
    (mul_le_mul_of_nonneg_left (two_arctan_lipschitz t u) (by positivity : 0≤(j:ℝ)+k))
  convert! h using 1 <;> ring

end BidiscBohr
