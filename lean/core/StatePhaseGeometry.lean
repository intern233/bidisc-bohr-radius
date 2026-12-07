import PolarBloch
import ReferenceScalarTail
open scoped ComplexConjugate
namespace BidiscBohr.SupportLayers
noncomputable section

def phaseDirection (z : ℂ) : ℂ := conj (z/(‖z‖:ℂ))

theorem phaseDirection_le_one (z : ℂ) : ‖phaseDirection z‖ ≤ 1 := by
  by_cases h : z=0
  · simp [phaseDirection,h]
  · simp [phaseDirection,norm_ne_zero_iff.mpr h]

private theorem direction_mul (a b : ℂ) :
    phaseDirection (a*b) = phaseDirection a * phaseDirection b := by
  simp only [phaseDirection,norm_mul,Complex.ofReal_mul,div_mul_div_comm,map_mul,map_div₀]

private theorem norm_sub_one_sq (z : ℂ) : ‖z-1‖^2 = ‖z‖^2-2*z.re+1 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,sub_zero]
  ring

def beta (γ : ℝ) := Real.sqrt (2-2*Real.sqrt (1-γ^2))

/-- Sharp tangent chord from the unit phase to the disk centered at one. -/
theorem direction_chord_one {z : ℂ} {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1)
    (hz : ‖z-1‖ ≤ γ) : ‖phaseDirection z - 1‖ ≤ beta γ := by
  have hd := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [norm_sub_one_sq] at hd
  have hγ : γ^2 < 1 := by nlinarith only [mul_pos (sub_pos.mpr h1) (by linarith : 0 < 1+γ)]
  have hre : 0 < z.re := by nlinarith only [hd,hγ,sq_nonneg ‖z‖]
  have hn : 0 < ‖z‖ := hre.trans_le (Complex.re_le_norm z)
  let c := z.re/‖z‖
  have hc : 0 ≤ c := div_nonneg hre.le hn.le
  have he : c*‖z‖ = z.re := div_mul_cancel₀ _ hn.ne'
  have hcos : Real.sqrt (1-γ^2) ≤ c := (Real.sqrt_le_left hc).2
    (by nlinarith only [sq_nonneg (‖z‖-c), hd, he])
  have hu : ‖phaseDirection z‖ = 1 := by simp [phaseDirection,hn.ne']
  have hreal : (phaseDirection z).re=c := by simp [phaseDirection,c,Complex.div_ofReal_re]
  have hu2 := norm_sub_one_sq (phaseDirection z)
  rw [hu,hreal] at hu2
  apply (le_of_sq_le_sq _ (Real.sqrt_nonneg _))
  rw [Real.sq_sqrt (by nlinarith only [hu2,hcos,sq_nonneg ‖phaseDirection z-1‖])]
  nlinarith only [hu2,hcos]

theorem phase_chord {a z : ℂ} {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1)
    (hz : ‖z-a‖ ≤ γ*‖a‖) : ‖phaseDirection z-phaseDirection a‖ ≤ beta γ := by
  by_cases h : a=0
  · subst a
    have he : z=0 := norm_eq_zero.mp (le_antisymm (by simpa using hz) (norm_nonneg _))
    simp [he,beta]
  · have ha := norm_pos_iff.mpr h
    have hg : ‖z/a-1‖ ≤ γ := by
      rw [div_sub_one h,norm_div,div_le_iff₀ ha]
      exact hz
    have hc : phaseDirection z = phaseDirection (z/a)*phaseDirection a := by
      rw [←direction_mul,div_mul_cancel₀ _ h]
    rw [hc,←sub_one_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (phaseDirection_le_one a)).trans
      (direction_chord_one h0 h1 hg)

/-- Rational upper estimate for the sharp chord factor in the small cap. -/
theorem beta_small {γ : ℝ} (h0 : 0 ≤ γ) (hg : γ ≤ 84/1000) :
    beta γ ≤ (1001/1000)*γ := by
  have hγ : γ^2 ≤ (84/1000:ℝ)^2 := pow_le_pow_left₀ h0 hg _
  have hp : 0 ≤ 1-γ^2 := by nlinarith only [hγ]
  let y := Real.sqrt (1-γ^2)
  have hy : y^2=1-γ^2 := Real.sq_sqrt hp
  have hylo : 9962/10000 ≤ y := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    nlinarith only [hy,hγ]
  have hyhi : y ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    nlinarith only [hy,sq_nonneg γ]
  have ident : (2-2*y)*(1+y)=2*γ^2 := by nlinarith only [hy]
  have hden : 2 ≤ (1001/1000:ℝ)^2*(1+y) := by linarith
  apply (Real.sqrt_le_left (by positivity)).2
  change 2-2*y ≤ _
  apply (le_of_mul_le_mul_right (a:=1+y) _ (by linarith))
  rw [ident,mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_right hden (sq_nonneg γ)]

/-- Bloch cap estimates for the density trace norm, the coefficient error
radius and the phase error radius. -/
theorem cap_geometry (u q x : ℝ) (hx : 0 ≤ x) (hx2 : x^2=u^2+q^2) (hxsmall : x ≤ 83/1000) :
    let b := 1-Real.sqrt (1-u^2-q^2)
    let w := Real.sqrt (x^2+b^2)
    let γ := Real.sqrt (u^2+b^2)
    0 ≤ b ∧ b ≤ (42/1000)*x ∧ w ≤ (1001/1000)*x ∧ γ ≤ w ∧ γ ≤ 84/1000 ∧
      beta γ ≤ (1001/1000)*γ := by
  let y := Real.sqrt (1-u^2-q^2)
  have hx' := pow_le_pow_left₀ hx hxsmall 2
  have hy : y^2=1-u^2-q^2 := Real.sq_sqrt (by nlinarith only [hx',hx2])
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hylo : 99/100 ≤ y := le_of_sq_le_sq (by nlinarith only [hx',hy,hx2]) hy0
  have hyhi : y ≤ 1 := le_of_sq_le_sq (by nlinarith only [hy,hx2,sq_nonneg x]) zero_le_one
  let b := 1-y
  have hb : 0 ≤ b := sub_nonneg.mpr hyhi
  have hby : b*(1+y)=x^2 := by dsimp [b]; nlinarith only [hy,hx2]
  have hbx : b ≤ (42/1000)*x := by
    apply (le_of_mul_le_mul_right (a:=1+y) _ (by linarith))
    rw [hby]
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr hxsmall),
      mul_nonneg hx (sub_nonneg.mpr hylo)]
  have hw : Real.sqrt (x^2+b^2) ≤ 1001/1000*x := by
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith only [pow_le_pow_left₀ hb hbx 2,sq_nonneg x]
  have hg : Real.sqrt (u^2+b^2) ≤ Real.sqrt (x^2+b^2) := by
    apply Real.sqrt_le_sqrt
    nlinarith only [hx2,sq_nonneg q]
  have hg' : Real.sqrt (u^2+b^2) ≤ 84/1000 := by linarith
  exact ⟨hb,hbx,hw,hg,hg',beta_small (Real.sqrt_nonneg _) hg'⟩

/-- Modulus and phase estimates for the actual coefficient array, using
the reciprocal minor at each index, including the diagonal and axes. -/
theorem polar_relative (c s u q : ℝ) (hcs : c^2+s^2=1) (j k : ℕ) :
    let a := polarModelCoeff c s 0 0 j k
    let z := polarModelCoeff c s u q j k
    let b := 1-Real.sqrt (1-u^2-q^2)
    ‖z-a‖ ≤ Real.sqrt (u^2+b^2)*‖a‖ := by
  let X := firstShift c j k
  let Y := firstShift c k j
  let Z := doubleShift c j k
  let A := c*(X+Y)/2-Z
  let B := s*(X+Y)/2
  let D := (X-Y)/2
  have hD : D^2 ≤ A^2+B^2 := by
    apply skew_sq_le_center_of_minor c s X Y Z hcs
    cases j with
    | zero => cases k <;> simp [X,Y,Z,firstShift,doubleShift]
    | succ j =>
      cases k with
      | zero => simp [X,Y,Z,firstShift,doubleShift]
      | succ k =>
        simp only [X,Y,Z,firstShift,doubleShift]
        rw [reciprocalCoeff_swap c k (j+1),← show reciprocalCoeff c (j+1) (k+1) =
          c*(reciprocalCoeff c j (k+1)+reciprocalCoeff c (j+1) k)-reciprocalCoeff c j k by
          rw [reciprocalCoeff]]
        exact reciprocalCoeff_minor_nonneg c (by nlinarith only [hcs,sq_nonneg s]) j k
  let b := 1-Real.sqrt (1-u^2-q^2)
  have h0 : polarModelCoeff c s 0 0 j k = (⟨A,B⟩:ℂ) := by
    rw [polarModelCoeff_explicit]; apply Complex.ext <;> simp [A,B,X,Y,Z] <;> ring
  have h1 : polarModelCoeff c s u q j k-polarModelCoeff c s 0 0 j k = (⟨u*D,-b*B⟩:ℂ) := by
    rw [h0,polarModelCoeff_explicit]
    apply Complex.ext <;> simp [A,B,D,b,X,Y,Z] <;> ring
  dsimp only
  rw [h1,h0]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow,Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  simp only [Complex.sq_norm,Complex.normSq_apply]
  change (u*D)*(u*D)+(-b*B)*(-b*B) ≤ (u^2+b^2)*(A*A+B*B)
  nlinarith only [mul_le_mul_of_nonneg_left hD (sq_nonneg u), sq_nonneg (b*A)]

#print axioms phase_chord
#print axioms cap_geometry
#print axioms polar_relative
end
end BidiscBohr.SupportLayers
