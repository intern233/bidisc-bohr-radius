import SeriesMoments

open MeasureTheory AddCircle
open scoped ComplexConjugate
namespace BidiscBohr.Support
noncomputable section
variable {T : ℝ} [Fact (0<T)]
abbrev Ind := ℕ × ℕ

def series (c : Ind → ℂ) (x : Torus T) := ∑' i, c i * character i.1 i.2 x

private theorem conj_char (a b : ℤ) (x : Torus T) :
    conj (character a b x)=character (-a) (-b) x := by simp [character,wave,fourier_neg]

theorem adjoint_series (c : Ind → ℂ) (x : Torus T) :
    conj (series c x) = ∑' i : Ind, conj (c i) * character (-(i.1:ℤ)) (-(i.2:ℤ)) x := by
  unfold series
  rw [Complex.conj_tsum]
  simp [conj_char]

theorem mode_continuous (c : Ind → ℂ) (hc : Summable (fun i => ‖c i‖)) :
    Continuous (series (T:=T) c) := by
  apply continuous_tsum (fun i => continuous_const.mul (char_cont (T:=T) _ _)) hc
  intro i x; simp [norm_mul,char_norm]

theorem analytic_coefficient (c : Ind → ℂ) (hc : Summable (fun i => ‖c i‖)) (p : Ind) :
    (∫ x : Torus T, character (-(p.1:ℤ)) (-(p.2:ℤ)) x * series c x ∂probability T) = c p := by
  unfold series
  rw [series_moment _ _ _ _ _ hc]
  have he (i : Ind) : (-(p.1:ℤ)+(i.1:ℤ)=0 ∧ -(p.2:ℤ)+(i.2:ℤ)=0) ↔ i=p := by
    constructor
    · rintro ⟨h1,h2⟩; apply Prod.ext <;> omega
    · rintro rfl; simp
  simp_rw [he]
  exact tsum_ite_eq _ _

theorem reflected_coefficient (c : Ind → ℂ) (hc : Summable (fun i => ‖c i‖)) (p : Ind) (hp : p≠(0,0)) :
    (∫ x : Torus T, character (-(p.1:ℤ)) (-(p.2:ℤ)) x * conj (series c x) ∂probability T) = 0 := by
  simp_rw [adjoint_series]
  have h' : Summable (fun i => ‖conj (c i)‖) := by simpa using hc
  rw [series_moment _ _ _ _ _ h']
  have h (i : Ind) : ¬ (-(p.1:ℤ) + -(i.1:ℤ) = 0 ∧ -(p.2:ℤ)+ -(i.2:ℤ)=0) := by
    rintro ⟨h1,h2⟩; apply hp; apply Prod.ext <;> dsimp <;> omega
  simp [h]

/-- The nonconstant first-quadrant moments of the unnormalized Hermitian
density are exactly the analytic coefficients. This holds entry by entry
for the sum of a matrix function and its conjugate transpose. -/
theorem hermitian_coefficient (c d : Ind → ℂ) (hc : Summable (fun i => ‖c i‖))
    (hd : Summable (fun i => ‖d i‖)) (p : Ind) (hp : p≠(0,0)) :
    (∫ x : Torus T, character (-(p.1:ℤ)) (-(p.2:ℤ)) x * (series c x + conj (series d x)) ∂probability T) = c p := by
  simp_rw [mul_add]
  have h₁ := (char_cont (T:=T) (-(p.1:ℤ)) (-(p.2:ℤ))).mul (mode_continuous c hc)
  have h₂ := (char_cont (T:=T) (-(p.1:ℤ)) (-(p.2:ℤ))).mul (Complex.continuous_conj.comp (mode_continuous d hd))
  have hi₁ : Integrable (fun x : Torus T => character (-(p.1:ℤ)) (-(p.2:ℤ)) x * series c x) (probability T) :=
    h₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable (fun x : Torus T => character (-(p.1:ℤ)) (-(p.2:ℤ)) x * conj (series d x)) (probability T) :=
    h₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add hi₁ hi₂,
    analytic_coefficient _ hc,reflected_coefficient _ hd _ hp,add_zero]

#print axioms hermitian_coefficient
end
end BidiscBohr.Support
