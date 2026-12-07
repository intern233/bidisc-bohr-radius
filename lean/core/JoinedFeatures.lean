import FeatureJets
import FeatureGram
import AnalyticFeatures
noncomputable section
open Optim.BohrRadius Optim.BohrRadius.PositiveReal Bidisc.Agler
open scoped ComplexOrder InnerProductSpace
namespace Bidisc.CoeffGram

def baseNode : DiscData := ⟨(0,0),by simp [unitBidisc]⟩

set_option maxHeartbeats 3000000 in
/-- One original UZ realization, its very same analytic feature coefficients,
    and the Gram matrices used by the numerical dual. All fields refer to the
    same unitary, base vector, and coefficient families. -/
structure JoinedFeatures (H : Pt → ℂ) (a : Coeff) (K L : Bidisc.Agler.Kernel DiscData)
    [Fact K.PosSemidef] [Fact L.PosSemidef] where
  F : Pt → RKHS.OfKernel K
  G : Pt → RKHS.OfKernel L
  U : DoubleState K L ≃ₗᵢ[ℂ] DoubleState K L
  b : ℕ → ℕ → RKHS.OfKernel K
  c : ℕ → ℕ → RKHS.OfKernel L
  coeff₁ : Bidisc.FeatureGerm.HasCoefficients F b
  coeff₂ : Bidisc.FeatureGerm.HasCoefficients G c
  feature_eq : ∀ i : DiscData, F i = feature K i ∧ G i = feature L i
  unit_state : ‖state K L baseNode‖=1
  values : ∀ i : DiscData, H i+1=2*⟪state K L baseNode,state K L i⟫_ℂ
  state_eq : ∀ i : DiscData, U (WithLp.toLp 2 (variableState (fun p : DiscData => p.val.1)
      (fun p : DiscData => p.val.2) K L i,(0:State K L))) =
        WithLp.toLp 2 (state K L i-state K L baseNode,0)
  gram_eq : ∀ r s : Multi, doubleGram b r s + doubleGram c r s -
    lowerShift true (doubleGram b) r s - lowerShift false (doubleGram c) r s = boundary a r s
  first_jet : let M := featureAction U
    b 0 0 = F baseNode ∧ c 0 0 = G baseNode ∧
      b 1 0 = (row₁ M).comp injectFirst (b 0 0) ∧ b 0 1 = (row₁ M).comp injectSecond (c 0 0) ∧
      c 1 0 = (row₂ M).comp injectFirst (b 0 0) ∧ c 0 1 = (row₂ M).comp injectSecond (c 0 0)
  unused₁ : ((unusedAction U).comp injectFirst) (b 0 0) = 0
  unused₂ : ((unusedAction U).comp injectSecond) (c 0 0) = 0

set_option maxHeartbeats 1500000 in
/-- The common witness from normalized positive-real H to unitarity, its scalar
    values, the degree-ten Gram input, and all four low-mode block observations. -/
theorem normalized_joined {H : Pt → ℂ} {a : Coeff} (hH : Normalized H) (ha : HasBidiscCoefficients H a) :
    ∃ (K L : Bidisc.Agler.Kernel DiscData) (hK : Fact K.PosSemidef) (hL : Fact L.PosSemidef),
      letI := hK
      letI := hL
      Nonempty (JoinedFeatures H a K L) := by
  obtain ⟨K,L,hK,hL,h⟩ := normalized_analytic_features_with_state hH
  let _ := hK
  let _ := hL
  obtain ⟨F,G,U,hF,hG,hFG,hn,hs,hU,hgram⟩ := h
  obtain ⟨b,hb⟩ := Bidisc.FeatureGerm.exists_coefficients hF
  obtain ⟨c,hc⟩ := Bidisc.FeatureGerm.exists_coefficients hG
  have jet := underlying_feature_jets baseNode U hb hc hFG hU
  have unused := unused_feature_base F G hF hG U (unused_feature_blocks baseNode U F G hFG hU)
  refine ⟨K,L,hK,hL,⟨⟨F,G,U,b,c,hb,hc,hFG,hn,hs,hU,?_,jet,?_,?_⟩⟩⟩
  · apply gram_of_actual_features ha hb hc
    intro x hx y hy; exact hgram ⟨x,hx⟩ ⟨y,hy⟩
  · rw [jet.1]; exact unused.1
  · rw [jet.2.1]; exact unused.2

#print axioms normalized_joined
end Bidisc.CoeffGram
