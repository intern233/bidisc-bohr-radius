import RadialDensity
import OriginalTarget
open MeasureTheory AddCircle Matrix Optim.BohrRadius Optim.BohrRadius.PositiveReal
open scoped ComplexConjugate ComplexOrder BigOperators
namespace BidiscBohr.Support
noncomputable section
variable {T : ℝ} [Fact (0<T)]
private theorem cont_int {f : Torus T → ℂ} (hf : Continuous f) : Integrable f (probability T) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable {F : ℂ × ℂ → M₂} {a : Fin 2 → Fin 2 → ℕ → ℕ → ℂ}
variable (hF : ∀ i j, AnalyticOn ℂ (fun p => F p i j) unitBidisc)
variable (ha : ∀ i j, HasBidiscCoefficients (fun p => F p i j) (a i j))
variable {σ : ℝ} (h₀ : 0≤σ) (h₁ : σ<1)
include hF ha h₀ h₁

theorem radial_continuous (i j : Fin 2) : Continuous (fun x : Torus T => F (radialPoint σ x) i j) := by
  have H := radial_series (T:=T) (hF i j) (ha i j) h₀ h₁
  simpa only [← H.2] using mode_continuous (T:=T) _ H.1

theorem density_continuous (i j : Fin 2) : Continuous (fun x : Torus T => density F σ x i j) :=
  (radial_continuous hF ha h₀ h₁ i j).add (Complex.continuous_conj.comp (radial_continuous hF ha h₀ h₁ j i))

theorem radial_mean (i j : Fin 2) :
    (∫ x : Torus T, F (radialPoint σ x) i j ∂probability T) = F (0,0) i j := by
  have H := radial_series (T:=T) (hF i j) (ha i j) h₀ h₁
  have h := analytic_coefficient (T:=T) _ H.1 (0,0)
  simp only [H.2,character,wave,Nat.cast_zero,neg_zero,fourier_zero,one_mul,radialCoeff,zero_add,pow_zero,mul_one] at h
  exact h.trans (BidiscBohr.Original.coeff_at_origin (ha i j)).symm

theorem density_mean (i j : Fin 2) :
    (∫ x : Torus T, density F σ x i j ∂probability T) = (F (0,0) + (F (0,0)).conjTranspose) i j := by
  have h₁' := cont_int (radial_continuous (T:=T) hF ha h₀ h₁ i j)
  have h₂ := cont_int (Complex.continuous_conj.comp (radial_continuous (T:=T) hF ha h₀ h₁ j i))
  change Integrable (fun x : Torus T => conj (F (radialPoint σ x) j i)) (probability T) at h₂
  change (∫ x : Torus T, F (radialPoint σ x) i j + conj (F (radialPoint σ x) j i) ∂probability T) = F (0,0) i j + conj (F (0,0) j i)
  rw [integral_add h₁' h₂,integral_conj,radial_mean hF ha h₀ h₁,radial_mean hF ha h₀ h₁]

theorem density_mixed (i j : Fin 2) (b d : ℤ) (hs : (b<0 ∧ 0<d) ∨ (0<b ∧ d<0)) :
    (∫ x : Torus T, character b d x * density F σ x i j ∂probability T)=0 := by
  let c (i j : Fin 2) := radialCoeff (fun k => a i j k.1 k.2) σ
  have H (i j : Fin 2) := radial_series (T:=T) (hF i j) (ha i j) h₀ h₁
  have H₁ := cont_int ((char_cont (T:=T) b d).mul (radial_continuous hF ha h₀ h₁ i j))
  have H₂ := cont_int ((char_cont (T:=T) b d).mul (Complex.continuous_conj.comp (radial_continuous hF ha h₀ h₁ j i)))
  change Integrable (fun x : Torus T => character b d x * F (radialPoint σ x) i j) (probability T) at H₁
  change Integrable (fun x : Torus T => character b d x * conj (F (radialPoint σ x) j i)) (probability T) at H₂
  change (∫ x : Torus T, character b d x * (F (radialPoint σ x) i j + conj (F (radialPoint σ x) j i)) ∂probability T)=0
  simp_rw [mul_add]
  rw [integral_add H₁ H₂]
  have ha' := (mixed_series (T:=T) (c i j) Prod.fst Prod.snd b d (H i j).1 hs).1
  have hb' := (mixed_series (T:=T) (fun k => conj (c j i k)) Prod.fst Prod.snd b d (by simpa using (H j i).1) hs).2
  change (∫ x : Torus T, character b d x * series (c i j) x ∂probability T)=0 at ha'
  simp only [c,(H i j).2] at ha'
  rw [ha',zero_add]
  simp_rw [← (H j i).2,adjoint_series]
  exact hb'

#print axioms density_mixed
end
end BidiscBohr.Support
