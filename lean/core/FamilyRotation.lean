import OriginalTarget
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open Optim.BohrRadius
namespace BidiscBohr.Original
noncomputable section

/-- Scalar multiplication and separate rotations of the two variables act on a
rational Taylor coefficient of bidegree (j,k) by s*x^j*y^k. -/
private theorem transform_ratCoeff (s x y n0 nz nw nzw az aw azw : ℂ) (j k : ℕ) :
    ratCoeff (s*n0) (s*nz*x) (s*nw*y) (s*nzw*x*y) (az*x) (aw*y) (azw*x*y) j k =
      s * ratCoeff n0 nz nw nzw az aw azw j k * x^j * y^k := by
  induction j,k using ratCoeff.induct with
  | case1 => simp [ratCoeff]
  | case2 j ih =>
    simp only [ratCoeff.eq_2, ih, pow_succ, pow_zero, mul_one]
    by_cases h : j = 0
    · subst j; simp; ring
    · simp [h]; ring
  | case3 k ih =>
    simp only [ratCoeff.eq_3, ih, pow_succ, pow_zero, mul_one]
    by_cases h : k = 0
    · subst k; simp; ring
    · simp [h]; ring
  | case4 j k h₁ h₂ h₃ =>
    simp only [ratCoeff.eq_4, h₁, h₂, h₃, pow_succ]
    by_cases h : j=0 ∧ k=0
    · obtain ⟨rfl,rfl⟩ := h; simp; ring
    · simp [h]; ring

/-- The public Jacob model at t=0 is the same normalized Herglotz coefficient
family up to a sign and unimodular rotations. -/
theorem exists_angle_gCoeff {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    ∃ θ ∈ angles, ∀ j k, ‖gCoeff L T 0 j k‖ = 2 * ‖coeff θ j k‖ := by
  let D : ℂ := (L:ℂ)+Complex.I*(T:ℂ)
  let E : ℂ := (T:ℂ)+Complex.I*(L:ℂ)
  let q : ℝ := ‖D‖
  let θ := E.arg
  let x : ℂ := -(Complex.I*(q:ℂ))/D
  have hD : D ≠ 0 := denom_D_ne_zero hL
  have hE : E ≠ 0 := denom_D_ne_zero hT
  have hq : 0 < q := norm_pos_iff.mpr hD
  have hqC : (q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have reE : E.re = T := by simp [E]
  have imE : E.im = L := by simp [E]
  have sqD : ‖D‖^2 = L^2+T^2 := by rw [Complex.sq_norm]; simp [D,Complex.normSq_apply,pow_two]
  have sqE : ‖E‖^2 = T^2+L^2 := by rw [Complex.sq_norm]; simp [E,Complex.normSq_apply,pow_two]
  have normE : ‖E‖ = q := by dsimp [q]; nlinarith [norm_nonneg E,norm_nonneg D]
  have hangle : θ ∈ angles := ⟨Complex.arg_nonneg_iff.mpr (imE ▸ hL.le),
    Complex.arg_le_pi_div_two_iff.mpr (Or.inl (reE ▸ hT.le))⟩
  have co : (Real.cos θ : ℂ) = (T:ℂ)/(q:ℂ) := by
    rw [show Real.cos θ = T/q by dsimp only [θ]; rw [Complex.cos_arg hE,reE,normE],Complex.ofReal_div]
  have si : (Real.sin θ : ℂ) = (L:ℂ)/(q:ℂ) := by
    rw [show Real.sin θ = L/q by dsimp only [θ]; rw [Complex.sin_arg,imE,normE],Complex.ofReal_div]
  have sqC : (q:ℂ)^2 = D*((L:ℂ)-Complex.I*(T:ℂ)) := by
    have hh : (q:ℂ)^2=(L:ℂ)^2+(T:ℂ)^2 := by exact_mod_cast sqD
    rw [hh]; dsimp [D]; ring_nf; simp [Complex.I_sq]
  have nx : ‖x‖ = 1 := by simp [x,q,hD]
  have hprod : x * (-x) = ((L:ℂ)-Complex.I*(T:ℂ))/D := by
    dsimp [x]
    field_simp [hD]
    linear_combination (norm := (ring_nf; simp [Complex.I_sq])) sqC
  have h1 : (-2:ℂ)*(phase θ/2)*x = gN10 L T 0 := by
    simp only [phase,co,si,x,gN10,add_zero,Complex.ofReal_one,one_mul]
    change _ = -((L:ℂ)-Complex.I*(T:ℂ))/D
    field_simp [hqC,hD] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  have h2 : (-2:ℂ)*(phase θ/2)*(-x) = gN01 L T 0 := by
    rw [mul_neg,h1]; simp [gN10,gN01]; ring
  have h3 : (-2:ℂ)*(-1)*x*(-x) = gN11 L T 0 := by
    rw [mul_assoc _ x (-x), hprod]
    simp [gN11,D]; ring
  have ha : -(Real.cos θ:ℂ)*x = gA10 L T 0 := by
    simp [co,x,gA10,D]
    field_simp [hqC,denom_D_ne_zero hL] <;> ring
  have hb : -(Real.cos θ:ℂ)*(-x) = gA01 L T 0 := by
    rw [mul_neg,ha]; simp [gA10,gA01,neg_div]
  have hc : (1:ℂ)*x*(-x) = gA11 L T 0 := by simpa [gA11,D] using hprod
  refine ⟨θ,hangle,fun j k => ?_⟩
  have h := transform_ratCoeff (-2) x (-x) 0 (phase θ/2) (phase θ/2) (-1)
    (-(Real.cos θ:ℂ)) (-(Real.cos θ:ℂ)) 1 j k
  rw [h1,h2,h3,ha,hb,hc,mul_zero] at h
  change ‖ratCoeff _ _ _ _ _ _ _ j k‖ = 2 * ‖coeff θ j k‖
  rw [h]; simp [coeff,norm_pow,nx]

end
end BidiscBohr.Original
