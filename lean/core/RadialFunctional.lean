import SupportPairing
open MeasureTheory AddCircle Matrix Optim.BohrRadius
open scoped ComplexConjugate ComplexOrder BigOperators
namespace BidiscBohr.Support
open SC
noncomputable section
set_option backward.isDefEq.respectTransparency false
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩
private theorem cInt {B : Type*} [NormedAddCommGroup B] {f : Torus 1 → B} (h : Continuous f) : Integrable f (probability 1) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable {F : ℂ × ℂ → M₂} {a : Fin 2 → Fin 2 → ℕ → ℕ → ℂ}
variable (hF : ∀ i j, AnalyticOn ℂ (fun p => F p i j) unitBidisc)
variable (ha : ∀ i j, HasBidiscCoefficients (fun p => F p i j) (a i j))
variable (hc : (F (0,0)).IsHermitian)
variable {σ : ℝ} (h₀ : 0≤σ) (h₁ : σ<1)
include hF ha hc h₀ h₁

theorem scaled_moment (i j : Fin 2) (p : Ind) :
    (mult p.1 p.2:ℂ)*(∫ x : Torus 1, character (-(p.1:ℤ)) (-(p.2:ℤ)) x*density F σ x i j ∂probability 1) =
      2*(σ:ℂ)^(p.1+p.2)*a i j p.1 p.2 := by
  by_cases e : p=(0,0)
  · subst p
    simp only [mult,zero_add,ite_true,Nat.cast_one,Nat.cast_zero,neg_zero,character,wave,fourier_zero,one_mul,pow_zero,mul_one]
    rw [density_mean hF ha h₀ h₁,hc.eq,Matrix.add_apply,← Original.coeff_at_origin (ha i j)]
    ring
  · rw [density_moment hF ha h₀ h₁ i j p e]
    have h : p.1+p.2≠0 := by rintro E; apply e; ext <;> omega
    simp only [mult,h,if_false,Nat.cast_ofNat]; ring

def momentValue (a : Fin 2 → Fin 2 → ℕ → ℕ → ℂ) (σ : ℝ) (p : Ind) (E : M₂) : ℝ :=
  (∑ i, ∑ j, E i j*(2*(σ:ℂ)^(p.1+p.2)*a i j p.1 p.2)).re

def modePair (p : Ind) (E : M₂) (P : Torus 1 → M₂) (x : Torus 1) : ℝ :=
  pairing (herm (fun i j => (mult p.1 p.2:ℂ)*character (-(p.1:ℤ)) (-(p.2:ℤ)) x*E i j)) (P x)

theorem mode_integral (p : Ind) (E : M₂) :
    Continuous (modePair p E (density F σ)) ∧
    (∫ x : Torus 1, modePair p E (density F σ) x ∂probability 1)=momentValue a σ p E := by
  let v (i j : Fin 2) (x : Torus 1) := (E i j*(mult p.1 p.2:ℂ))*(character (-(p.1:ℤ)) (-(p.2:ℤ)) x*density F σ x i j)
  have hv (i j : Fin 2) : Continuous (v i j) := continuous_const.mul ((char_cont _ _).mul (density_continuous hF ha h₀ h₁ i j))
  have hV : Continuous (fun x => ∑ i : Fin 2, ∑ j : Fin 2, v i j x) := by fun_prop (disch := exact hv _ _)
  have hh (x : Torus 1) : (density F σ x).IsHermitian := by simp [density,Matrix.IsHermitian,add_comm]
  have eq : modePair p E (density F σ) = fun x => (∑ i : Fin 2, ∑ j : Fin 2, v i j x).re := by
    funext x
    unfold modePair
    refine (herm_pairing (fun i j : Fin 2 => (mult p.1 p.2:ℂ)*character (-(p.1:ℤ)) (-(p.2:ℤ)) x*E i j) _ (hh x)).trans ?_
    unfold complexPair
    apply congrArg Complex.re
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    dsimp only [v]; ring
  rw [eq]
  refine ⟨Complex.continuous_re.comp hV,?_⟩
  rw [show (∫ x : Torus 1, (∑ i : Fin 2, ∑ j : Fin 2, v i j x).re ∂probability 1) = (∫ x : Torus 1, ∑ i : Fin 2, ∑ j : Fin 2, v i j x ∂probability 1).re from integral_re (cInt hV)]
  unfold momentValue
  apply congrArg Complex.re
  rw [integral_finsetSum Finset.univ (f:=fun i x => ∑ j : Fin 2, v i j x) (fun i _ => cInt (by fun_prop (disch := exact hv _ _)))]
  apply Finset.sum_congr rfl; intro i _
  rw [integral_finsetSum Finset.univ (f:=fun j => v i j) (fun j _ => cInt (hv i j))]
  apply Finset.sum_congr rfl; intro j _
  dsimp only [v]
  rw [integral_const_mul,mul_assoc,scaled_moment hF ha hc h₀ h₁]

def totalMoment (A : ℕ → ℕ → ℕ → ℕ → ℂ) (r σ : ℝ) (a : Fin 2 → Fin 2 → ℕ → ℕ → ℂ) : ℝ :=
  ((simplex 12).map (fun p => momentValue a σ p (fun i j => symbolEntry A r p.1 p.2 i j))).sum

theorem truncated_integral (A : ℕ → ℕ → ℕ → ℕ → ℂ) (r : ℝ) :
    (∫ x : Torus 1, pairing (truncatedSymbol A r (unitChar x.1) (unitChar x.2)) (density F σ x) ∂probability 1) =
      totalMoment A r σ a := by
  let E (p : Ind) : M₂ := fun i j => symbolEntry A r p.1 p.2 i j
  let v (p : Ind) := modePair p (E p) (density F σ)
  have h (p : Ind) := mode_integral hF ha hc h₀ h₁ p (E p)
  have pair (x : Torus 1) (s : List Ind) :
      pairing ((s.map fun p => herm (fun i j : Fin 2 => (mult p.1 p.2:ℂ)*character (-(p.1:ℤ)) (-(p.2:ℤ)) x*E p i j)).sum) (density F σ x) =
      (s.map fun p => v p x).sum := by
    induction s with
    | nil => simp [pairing]
    | cons p s ih => simp only [List.map_cons,List.sum_cons,pairing_add,ih]; rfl
  have pt (x : Torus 1) : pairing (truncatedSymbol A r (unitChar x.1) (unitChar x.2)) (density F σ x) = ((simplex 12).map fun p => v p x).sum := by
    rw [truncated_eq]
    simp_rw [unitChar_monomial]
    exact pair x _
  simp_rw [pt]
  change _ = ((simplex 12).map (fun p => momentValue a σ p (E p))).sum
  generalize simplex 12 = s
  have continuous_sum (l : List Ind) : Continuous (fun x => (l.map fun p => v p x).sum) := by
    induction l with
    | nil => exact continuous_const
    | cons p l ih => exact (h p).1.add ih
  induction s with
  | nil => simp
  | cons p s ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [integral_add (cInt (h p).1) (cInt (continuous_sum s)),ih,(h p).2]

#print axioms truncated_integral
end
end BidiscBohr.Support
