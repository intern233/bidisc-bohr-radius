import GermCalc
noncomputable section
open Optim.BohrRadius
open scoped InnerProductSpace
namespace Bidisc.CoeffGram
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem map_feature {g : ℂ × ℂ → E} {b : ℕ → ℕ → E} (hg : Bidisc.FeatureGerm.HasCoefficients g b)
    (A : E →L[ℂ] F) : Bidisc.FeatureGerm.HasCoefficients (fun p => A (g p)) (fun j k => A (b j k)) := by
  obtain ⟨r,hr,hr1,hs⟩ := hg
  refine ⟨r,hr,hr1,fun z w hz hw => ?_⟩
  simpa only [map_smul] using A.hasSum (hs z w hz hw)

theorem feature_germ_unique {g : ℂ × ℂ → E} {b c : ℕ → ℕ → E}
    (hb : Bidisc.FeatureGerm.HasCoefficients g b) (hc : Bidisc.FeatureGerm.HasCoefficients g c) : b=c := by
  funext j k; apply ext_inner_left ℂ; intro x
  exact congrFun (congrFun (coefficients_unique (germ_inner hb x) (germ_inner hc x)) j) k

/-- The constant and first two coefficients of an actual analytic affine state
    recurrence. This identifies the two feature defect columns with the unitary images. -/
theorem mixed_state_first {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {g : ℂ × ℂ → E} {b : ℕ → ℕ → E} (hb : Bidisc.FeatureGerm.HasCoefficients g b)
    {p₁ : ℂ × ℂ → F} {c₁ : ℕ → ℕ → F} (h₁ : Bidisc.FeatureGerm.HasCoefficients p₁ c₁)
    {p₂ : ℂ × ℂ → G} {c₂ : ℕ → ℕ → G} (h₂ : Bidisc.FeatureGerm.HasCoefficients p₂ c₂)
    (A : F →L[ℂ] E) (B : G →L[ℂ] E) (v : E) (he : ∀ p ∈ unitBidisc,
      g p = v+p.1 • A (p₁ p)+p.2 • B (p₂ p)) : b 0 0=v ∧ b 1 0=A (c₁ 0 0) ∧ b 0 1=B (c₂ 0 0) := by
  have hrec (x : E) (j k : ℕ) : ⟪x,b j k⟫_ℂ = constCoeff ⟪x,v⟫_ℂ j k +
      shiftCoeff true (fun j k => ⟪x,A (c₁ j k)⟫_ℂ) j k + shiftCoeff false (fun j k => ⟪x,B (c₂ j k)⟫_ℂ) j k := by
    have rhs := germ_add (germ_add (germ_const ⟪x,v⟫_ℂ) (germ_shift (germ_inner (map_feature h₁ A) x) true))
      (germ_shift (germ_inner (map_feature h₂ B) x) false)
    have h := coefficients_unique (germ_congr (germ_inner hb x) (fun p hp =>
      show ⟪x,g p⟫_ℂ = ⟪x,v⟫_ℂ+p.1*⟪x,A (p₁ p)⟫_ℂ+p.2*⟪x,B (p₂ p)⟫_ℂ by
        conv_lhs => rw [he p hp]
        simp only [inner_add_right,inner_smul_right])) rhs
    exact congrFun (congrFun h j) k
  have h0 : b 0 0=v := ext_inner_left ℂ fun x => by simpa [constCoeff,shiftCoeff] using hrec x 0 0
  exact ⟨h0,ext_inner_left ℂ fun x => by simpa [constCoeff,shiftCoeff] using hrec x 1 0,
    ext_inner_left ℂ fun x => by simpa [constCoeff,shiftCoeff] using hrec x 0 1⟩

theorem state_first {g : ℂ × ℂ → E} {b : ℕ → ℕ → E} (hb : Bidisc.FeatureGerm.HasCoefficients g b)
    (A B : E →L[ℂ] E) (v : E) (he : ∀ p ∈ unitBidisc,
      g p = v+p.1 • A (g p)+p.2 • B (g p)) : b 0 0=v ∧ b 1 0=A v ∧ b 0 1=B v := by
  obtain ⟨h0,h1,h2⟩ := mixed_state_first hb hb hb A B v he
  exact ⟨h0,h0 ▸ h1,h0 ▸ h2⟩

#print axioms mixed_state_first
#print axioms state_first
end Bidisc.CoeffGram
