import FeatureBlocks
import StateCoefficients
noncomputable section
open Optim.BohrRadius Bidisc.Agler
namespace Bidisc.CoeffGram

/-- The four actual degree-one coefficients of the two analytic features are
    the four concrete block observations of the same original unitary realization. -/
theorem underlying_feature_jets {K L : Bidisc.Agler.Kernel DiscData} [Fact K.PosSemidef] [Fact L.PosSemidef]
    (o : DiscData) (U : DoubleState K L ≃ₗᵢ[ℂ] DoubleState K L)
    {F : ℂ × ℂ → RKHS.OfKernel K} {G : ℂ × ℂ → RKHS.OfKernel L}
    {b : ℕ → ℕ → RKHS.OfKernel K} {c : ℕ → ℕ → RKHS.OfKernel L}
    (hb : Bidisc.FeatureGerm.HasCoefficients F b) (hc : Bidisc.FeatureGerm.HasCoefficients G c)
    (hFG : ∀ i : DiscData, F i = feature K i ∧ G i = feature L i)
    (hU : ∀ i : DiscData, U (WithLp.toLp 2 (variableState (fun p : DiscData => p.val.1)
      (fun p : DiscData => p.val.2) K L i,(0:State K L))) = WithLp.toLp 2 (state K L i-state K L o,0)) :
    let M := featureAction U
    b 0 0 = F o ∧ c 0 0 = G o ∧
      b 1 0 = (row₁ M).comp injectFirst (b 0 0) ∧ b 0 1 = (row₁ M).comp injectSecond (c 0 0) ∧
      c 1 0 = (row₂ M).comp injectFirst (b 0 0) ∧ c 0 1 = (row₂ M).comp injectSecond (c 0 0) := by
  let M := featureAction U
  have eq := feature_block_equations o U F G hFG hU
  have a := mixed_state_first hb hb hc ((row₁ M).comp injectFirst) ((row₁ M).comp injectSecond)
    (F o) (fun p hp => (eq ⟨p,hp⟩).1)
  have a' := mixed_state_first hc hb hc ((row₂ M).comp injectFirst) ((row₂ M).comp injectSecond)
    (G o) (fun p hp => (eq ⟨p,hp⟩).2)
  exact ⟨a.1,a'.1,a.2.1,a.2.2,a'.2.1,a'.2.2⟩

#print axioms underlying_feature_jets
end Bidisc.CoeffGram
