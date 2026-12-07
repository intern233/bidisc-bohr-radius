import KernelGerm
import AnalyticFeatures
noncomputable section
open Optim.BohrRadius Optim.BohrRadius.PositiveReal
open scoped ComplexOrder InnerProductSpace
namespace Bidisc.CoeffGram

/-- The normalization on page 5. The feature kernels reconstruct H divided by two,
    so the matrix used with the numerical dual is twice their ordinary Gram matrix. -/
def doubleGram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (b : ℕ → ℕ → E) : CM :=
  coGram b + coGram b

theorem doubleGram_psd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (b : ℕ → ℕ → E) :
    (doubleGram b).PosSemidef := (coGram_psd b).add (coGram_psd b)

/-- The polarized kernel identity gives the full coefficient Gram recurrence for the very
    feature coefficients in the realization, with no truncation loss in any entry. -/
theorem gram_of_actual_features {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {H : Pt → ℂ} {a : Coeff} (ha : HasBidiscCoefficients H a)
    {g : Pt → E} {f : Pt → F} {b : ℕ → ℕ → E} {c : ℕ → ℕ → F}
    (hb : Bidisc.FeatureGerm.HasCoefficients g b) (hc : Bidisc.FeatureGerm.HasCoefficients f c)
    (he : ∀ x ∈ unitBidisc, ∀ y ∈ unitBidisc, star (H x)+H y =
      2*((1-star x.1*y.1)*⟪g x,g y⟫_ℂ + (1-star x.2*y.2)*⟪f x,f y⟫_ℂ)) (r s : Multi) :
    doubleGram b r s + doubleGram c r s - lowerShift true (doubleGram b) r s -
      lowerShift false (doubleGram c) r s = boundary a r s := by
  have h := bi_unique (bi_boundary ha)
    (bi_scale (bi_add (bi_defect (bi_gram hb) true) (bi_defect (bi_gram hc) false)) 2) he
  have e := congrFun (congrFun h r) s
  change boundary a r s = 2 * (coGram b r s - lowerShift true (coGram b) r s +
      (coGram c r s - lowerShift false (coGram c) r s)) at e
  rw [e]
  simp only [doubleGram,Matrix.add_apply,lowerShift,if_true,if_false]
  by_cases hr : 0 < r.1 ∧ 0 < s.1 <;> by_cases hs : 0 < r.2 ∧ 0 < s.2 <;> simp [hr,hs] <;> ring

/-- Every normalized positive-real holomorphic function on the bidisc admits the
    two positive coefficient matrices in the original degree-ten dual's normalization.
    The identity holds on all monomials and hence on every downward-closed truncation. -/
theorem normalized_gram {H : Pt → ℂ} {a : Coeff} (hH : Normalized H) (ha : HasBidiscCoefficients H a) :
    ∃ G₁ G₂ : CM, G₁.PosSemidef ∧ G₂.PosSemidef ∧ ∀ r c : Multi,
      G₁ r c + G₂ r c - lowerShift true G₁ r c - lowerShift false G₂ r c = boundary a r c := by
  obtain ⟨K,L,hK,hL,h⟩ := Bidisc.Agler.normalized_analytic_features hH
  let _ := hK
  let _ := hL
  obtain ⟨g,f,hg,hf,he⟩ := h
  obtain ⟨b,hb⟩ := Bidisc.FeatureGerm.exists_coefficients hg
  obtain ⟨c,hc⟩ := Bidisc.FeatureGerm.exists_coefficients hf
  refine ⟨doubleGram b,doubleGram c,doubleGram_psd b,doubleGram_psd c,?_⟩
  apply gram_of_actual_features ha hb hc
  intro x hx y hy
  exact he ⟨x,hx⟩ ⟨y,hy⟩

#print axioms gram_of_actual_features
#print axioms normalized_gram
end Bidisc.CoeffGram
