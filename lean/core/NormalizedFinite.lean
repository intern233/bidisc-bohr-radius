import FeatureGram
import DegreeTen
import FirstRotation

open Matrix Finset
open scoped BigOperators ComplexConjugate ComplexOrder
namespace Bidisc.CoeffGram
open Optim.BohrRadius PositiveReal
noncomputable section

/-- Produces the two actual degree-10 Gram matrices from the holomorphic
function and its Taylor germ, in the original manuscript's monomial order. -/
theorem normalized_degree_ten {H : ℂ × ℂ → ℂ} {a : ℕ → ℕ → ℂ}
    (hH : Normalized H) (ha : HasBidiscCoefficients H a) :
    ∃ K L : Matrix (Fin 66) (Fin 66) ℂ, K.PosSemidef ∧ L.PosSemidef ∧
      K+L-J true*K*(J true).conjTranspose-J false*L*(J false).conjTranspose =
        firstBoundary 0 (fun i => a (monomial i).1 (monomial i).2) := by
  obtain ⟨G₁,G₂,h1,h2,hg⟩ := normalized_gram hH ha
  exact ⟨small G₁,small G₂,small_psd h1,small_psd h2,finite_gram_identity G₁ G₂ a hg⟩

def supportPhase (z : ℂ) : ℂ := if z=0 then 1 else z/(‖z‖:ℂ)

theorem supportPhase_properties (z : ℂ) :
    ‖supportPhase z‖=1 ∧ supportPhase z * conj z = (‖z‖:ℂ) := by
  by_cases he : z=0
  · simp [supportPhase,he]
  · have hn : ‖z‖≠0 := (norm_pos_iff.mpr he).ne'
    constructor
    · simp [supportPhase,he,norm_div,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _),hn]
    · rw [supportPhase,if_neg he,div_mul_eq_mul_div,Complex.mul_conj,← Complex.sq_norm]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hn]

/-- The dual degree-ten estimate has no kernel or Gram-matrix assumptions
on the Schur side. Its only certificate input concerns a finite matrix Z
and its two prescribed shifts. -/
theorem bound_of_dual {H : ℂ × ℂ → ℂ} {a : ℕ → ℕ → ℂ}
    (hH : Normalized H) (ha : HasBidiscCoefficients H a) (rad : Fin 66 → ℝ) (B : ℝ)
    (dual : ∀ u : Fin 66 → ℂ, (∀ i, ‖u i‖=1) → u 1=1 → u 2=1 → ∃ Z : Matrix (Fin 66) (Fin 66) ℂ,
      (shiftDual (J true) Z).PosSemidef ∧ (shiftDual (J false) Z).PosSemidef ∧
      (∀ i, Z 0 i = conj (Z i 0)) ∧
      ∀ i, Z i 0 = if i=0 then -(B:ℂ)/2 else (rad i:ℂ)*u i/2) :
    (∑ i : Fin 66, if i=0 then 0 else rad i*‖a (monomial i).1 (monomial i).2‖) ≤ B := by
  obtain ⟨_,_,H',b,_,_,_,_,hH',hb,hba,h10,h01⟩ := normalize_first hH ha
  let h (i : Fin 66) := b (monomial i).1 (monomial i).2
  let u (i : Fin 66) := supportPhase (h i)
  have hr (z : ℂ) : supportPhase (‖z‖:ℂ)=1 := by
    by_cases hz : z=0
    · simp [hz,supportPhase]
    · have hn := norm_ne_zero_iff.mpr hz
      simp [supportPhase,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z),hn]
  have u1 : u 1=1 := by change supportPhase (b 1 0)=1; rw [h10]; exact hr _
  have u2 : u 2=1 := by change supportPhase (b 0 1)=1; rw [h01]; exact hr _
  obtain ⟨Z,hZ1,hZ2,hZr,hZc⟩ := dual u (fun i => (supportPhase_properties (h i)).1) u1 u2
  obtain ⟨K,L,hK,hL,hG⟩ := normalized_degree_ten hH' hb
  have h0 : h 0 = 1 := (coefficient_zero hb).trans hH'.2.1
  have he := majorant_le_of_positive_dual _ _ _ _ _ _ h u rad B hG hK hL hZ1 hZ2 h0 hZr hZc
    (fun i _ => (supportPhase_properties (h i)).2)
  simpa only [h,hba] using he

#print axioms normalized_degree_ten
#print axioms bound_of_dual
end
end Bidisc.CoeffGram
