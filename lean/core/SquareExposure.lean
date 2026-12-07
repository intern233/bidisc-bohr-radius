import C59a
import Mathlib.Analysis.Complex.AbsMax

/-! Quantitative strictness of a unital functional at an interior bidisc radius.
The analytic polynomial 3-4z+z² has nonnegative real part on the closed disc. -/
namespace BidiscBohr.Strict
noncomputable section

def defectPoly (z : ℂ) := 3-4*z+z^2

theorem defectPoly_re {z : ℂ} (hz : ‖z‖≤1) : 0≤(defectPoly z).re := by
  have hn : z.re^2+z.im^2 ≤ 1 := by
    have he := Complex.sq_norm z
    have ha := sq_le_sq' (by linarith [norm_nonneg z] : -(1:ℝ)≤‖z‖) hz
    simp only [Complex.normSq_apply] at he
    nlinarith
  simp [defectPoly,sq,Complex.mul_re]
  nlinarith [sq_nonneg (1-z.re)]

theorem defectPoly_norm {z : ℂ} (hz : ‖z‖≤1) : ‖defectPoly z‖≤8 := by
  calc
    ‖3-4*z+z^2‖ ≤ ‖3-4*z‖+‖z^2‖ := norm_add_le _ _
    _ ≤ (‖(3:ℂ)‖+‖4*z‖)+‖z^2‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ 8 := by
      rw [norm_mul,norm_pow]
      norm_num
      nlinarith [sq_nonneg ‖z‖,sq_le_sq' (by linarith [norm_nonneg z] : -(1:ℝ)≤‖z‖) hz]

theorem disc_test {z : ℂ} (hz : ‖z‖≤1) {t : ℝ} (ht : 0≤t) :
    ‖1-(t:ℂ)*defectPoly z‖ ≤ 1+32*t^2 := by
  let d := defectPoly z
  have hn : ‖d‖≤8 := defectPoly_norm hz
  have hr : 0≤d.re := defectPoly_re hz
  have hh : ‖1-(t:ℂ)*d‖^2 = 1 - 2*t*d.re+t^2*‖d‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have he : ‖d‖^2≤8^2 := sq_le_sq' (by linarith [norm_nonneg d]) hn
  apply le_of_sq_le_sq _ (by positivity)
  change ‖1-(t:ℂ)*d‖^2≤_
  rw [hh]
  nlinarith [mul_nonneg ht hr,mul_le_mul_of_nonneg_left he (sq_nonneg t),sq_nonneg (t^2)]

theorem square_cost (x y : ℂ)
    (h : ∀ t : ℝ, 0<t → (1-(t:ℂ)*(3-4*x+y)).re ≤ 1+32*t^2) :
    1-y.re ≤ 4*(1-x.re) := by
  by_contra! hbad
  let t := (4*x.re-y.re-3)/64
  have ht : 0<t := by dsimp [t]; linarith
  have he := h t ht
  simp [Complex.sub_re, Complex.add_re, Complex.mul_re] at he
  dsimp [t] at he
  nlinarith [sq_pos_of_pos ht]

end
end BidiscBohr.Strict
