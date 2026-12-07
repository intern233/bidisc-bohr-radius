import HermitianMoments
import GlobalAnalytic
import SupportMeasure
open MeasureTheory AddCircle Matrix Optim.BohrRadius Optim.BohrRadius.PositiveReal
open scoped ComplexConjugate ComplexOrder BigOperators
namespace BidiscBohr.Support
noncomputable section
variable {T : ℝ} [Fact (0<T)]
abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ

def radialCoeff (a : Ind → ℂ) (σ : ℝ) (i : Ind) := a i * (σ:ℂ)^(i.1+i.2)

def radialPoint (σ : ℝ) (x : Torus T) : ℂ × ℂ :=
  ((σ:ℂ)*fourier 1 x.1,(σ:ℂ)*fourier 1 x.2)

private theorem fourier_pow (n : ℕ) (x : AddCircle T) : (fourier 1 x)^n=fourier (n:ℤ) x := by
  induction n with
  | zero => simp [fourier_zero]
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,fourier_add]

theorem radial_mem {σ : ℝ} (h₀ : 0≤σ) (h₁ : σ<1) (x : Torus T) : radialPoint σ x ∈ unitBidisc := by
  constructor <;> dsimp only [radialPoint] <;> rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h₀,show ‖fourier 1 _‖=1 from Circle.norm_coe _,mul_one] <;> exact h₁

theorem radial_series {f : ℂ × ℂ → ℂ} {a : ℕ → ℕ → ℂ} (hf : AnalyticOn ℂ f unitBidisc)
    (ha : HasBidiscCoefficients f a) {σ : ℝ} (h₀ : 0≤σ) (h₁ : σ<1) :
    Summable (fun i => ‖radialCoeff (fun i => a i.1 i.2) σ i‖) ∧
    ∀ x : Torus T, series (radialCoeff (fun i => a i.1 i.2) σ) x = f (radialPoint σ x) := by
  have hn : ‖(σ:ℂ)‖<1 := by simpa [Complex.norm_real,abs_of_nonneg h₀] using h₁
  constructor
  · have h := (global_taylor_analytic hf ha hn hn).summable.norm
    simpa only [radialCoeff,pow_add,mul_assoc] using h
  · intro x
    have h := radial_mem h₀ h₁ x
    apply HasSum.tsum_eq
    apply (global_taylor_analytic hf ha h.1 h.2).congr_fun
    rintro ⟨i,j⟩
    change a i j * (σ:ℂ)^(i+j) * (fourier (i:ℤ) x.1 * fourier (j:ℤ) x.2) = a i j * ((σ:ℂ)*fourier 1 x.1)^i * ((σ:ℂ)*fourier 1 x.2)^j
    rw [mul_pow,mul_pow,pow_add,fourier_pow,fourier_pow]
    ring

def density (F : ℂ × ℂ → M₂) (σ : ℝ) (x : Torus T) : M₂ :=
  F (radialPoint σ x) + (F (radialPoint σ x)).conjTranspose

theorem density_positive {F : ℂ × ℂ → M₂} (hF : ∀ p∈unitBidisc, (F p+(F p).conjTranspose).PosSemidef)
    {σ : ℝ} (h₀ : 0≤σ) (h₁ : σ<1) (x : Torus T) : (density F σ x).PosSemidef :=
  hF _ (radial_mem h₀ h₁ x)

theorem density_moment {F : ℂ × ℂ → M₂} {a : Fin 2 → Fin 2 → ℕ → ℕ → ℂ}
    (hF : ∀ i j, AnalyticOn ℂ (fun p => F p i j) unitBidisc)
    (ha : ∀ i j, HasBidiscCoefficients (fun p => F p i j) (a i j))
    {σ : ℝ} (h₀ : 0≤σ) (h₁ : σ<1) (i j : Fin 2) (p : Ind) (hp : p≠(0,0)) :
    (∫ x : Torus T, character (-(p.1:ℤ)) (-(p.2:ℤ)) x * density F σ x i j ∂probability T) =
    a i j p.1 p.2*(σ:ℂ)^(p.1+p.2) := by
  let c (i j : Fin 2) := radialCoeff (fun k => a i j k.1 k.2) σ
  have h (i j : Fin 2) := radial_series (T:=T) (hF i j) (ha i j) h₀ h₁
  have H := hermitian_coefficient (T:=T) (c i j) (c j i) (h i j).1 (h j i).1 p hp
  simpa only [c,(h i j).2,(h j i).2,density,Matrix.add_apply,Matrix.conjTranspose_apply,Complex.star_def,radialCoeff] using H

#print axioms density_moment
end
end BidiscBohr.Support
