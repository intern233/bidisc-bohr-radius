import FrozenWinner
import JoinedSignedModel

namespace Bohr135.Sector
open BidiscBohr Optim.BohrRadius Optim.BohrRadius.PositiveReal Bidisc.Agler
open BidiscBohr.Certificate.Frozen Bidisc.CoeffGram
open scoped ComplexOrder MatrixOrder
noncomputable section

theorem rectangle_norm_congr {a b : Coeff} (hab : ∀ j k, ‖a j k‖=‖b j k‖) (r : ℝ) (N : ℕ) :
    finiteMajorant (withoutConstant a) r N=finiteMajorant (withoutConstant b) r N := by
  have h (j k : ℕ) : ‖withoutConstant a j k‖=‖withoutConstant b j k‖ := by
    by_cases e : j=0 ∧ k=0 <;> simp [withoutConstant,e,hab]
  simp only [finiteMajorant,h]

/-- The only function-dependent comparison needed after checking the frozen
degree-ten matrices. The positive-real germ has already been transferred to
the same signed model as its true Taylor coefficients. -/
def ModelComparisonAt (r : ℝ) : Prop :=
  ∀ {H : Pt → ℂ} {c w : Coeff} {θ t : ℝ} (M : SignedModel H c w θ t),
    θ∈Original.angles → 0≤t → t≤1/20000 →
    ∀ N, finiteMajorant (withoutConstant M.coeff) r N≤Original.familyMaximum r

theorem main_of_phase_and_signed
    (hphase : ∀ u : Fin 66 → ℂ, (∀ i, ‖u i‖=1) → u 1=1 → u 2=1 → FrozenPhaseAlternative u)
    (hmodel : ModelComparisonAt Original.modelRadius) : Original.MainStatement := by
  apply Original.main_iff_universal_at_model.mpr
  intro H a hH ha N
  by_contra! hw
  have hwin := model_winner_of_rectangle hH ha Original.modelRadius_spec.1.1.le
    (Original.modelRadius_lt_hi.le.trans (by norm_num [Original.hi,Original.lowerNumerator,Bohr135.Bootstrap.radiusQ])) N hw
  obtain ⟨G,b,hG,hb,hba,_,K,L,hK,hL,J₀,hpol⟩ := oriented_winner_of_phase_alternative hphase hH ha hwin
  let _ := hK
  let _ := hL
  obtain ⟨θ,t,α,β,hθ₀,hθ₁,ht₀,ht₁,_,_,M,hterm,_,_⟩ := J₀.signed_of_strong hb (fun _ _ => 0) hpol
  have he := hmodel M ⟨hθ₀,hθ₁⟩ ht₀ (by linarith only [ht₁]) N
  rw [rectangle_norm_congr (fun j k => (hterm j k).trans (hba j k)),Original.modelRadius_spec.2] at he
  exact hw.not_ge he

theorem main_of_frozen_and_signed
    (hr : ∀ b, (originalResidual b).PosSemidef) (hc : ∀ b k, (originalCube b k).PosSemidef)
    (hphase : ∀ u : Fin 66 → ℂ, (∀ i, ‖u i‖=1) → u 1=1 → u 2=1 → FrozenPhaseAlternative u)
    (hmodel : ModelComparisonAt Original.modelRadius) : Original.MainStatement := by
  exact main_of_phase_and_signed hphase hmodel

#print axioms main_of_frozen_and_signed
end
end Bohr135.Sector
