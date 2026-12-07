import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Mixed Fourier frequencies vanish on analytic monomials and their complex
conjugates. All integrals use probability Haar measures on both circles. -/
open MeasureTheory AddCircle
open scoped ComplexConjugate BigOperators
namespace BidiscBohr.Support
noncomputable section
variable {T : ℝ} [Fact (0<T)]

theorem mean_char (n : ℤ) :
    (∫ x : AddCircle T, fourier n x ∂haarAddCircle) = if n=0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T:=T) n) 0
  by_cases e : n=0
  · subst n; simp [fourier_zero]
  · simpa [fourierCoeff, fourier_zero,Pi.single_apply,e,Ne.symm e] using h

def wave (a b : ℤ) (x y : AddCircle T) : ℂ := fourier a x * fourier b y

private theorem wave_mul (a b c d : ℤ) (x y : AddCircle T) :
    wave a b x y * wave c d x y = wave (a+c) (b+d) x y := by
  simp only [wave,fourier_add]; ring

private theorem wave_conj (a b : ℤ) (x y : AddCircle T) :
    conj (wave a b x y) = wave (-a) (-b) x y := by
  simp only [wave,map_mul,fourier_neg]

def avg (f : AddCircle T → AddCircle T → ℂ) : ℂ :=
  ∫ x, ∫ y, f x y ∂haarAddCircle ∂haarAddCircle

theorem mean_wave (a b : ℤ) :
    avg (T:=T) (wave a b) = if a=0 ∧ b=0 then 1 else 0 := by
  simp only [avg,wave,integral_const_mul,integral_mul_const,mean_char]
  by_cases h : a=0 <;> by_cases g : b=0 <;> simp [h,g]

/-- A strictly mixed frequency is orthogonal both to every analytic monomial
and to its complex conjugate. -/
theorem mixed_orthogonal (p q : ℕ) (a b : ℤ) (h : (0<a ∧ b<0) ∨ (a<0 ∧ 0<b)) :
    avg (T:=T) (fun x y => wave a b x y * wave p q x y) = 0 ∧
    avg (T:=T) (fun x y => wave a b x y * conj (wave p q x y)) = 0 := by
  simp only [wave_conj,wave_mul,mean_wave,ite_eq_right_iff]
  constructor <;> intro he <;> exfalso <;> rcases h with h | h <;> omega

#print axioms mixed_orthogonal
end
end BidiscBohr.Support
