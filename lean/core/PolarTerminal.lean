import TerminalRowData
import SignedModelClosure
import AxisRegistry
import ADRegistry

open Optim.BohrRadius Bidisc.Agler
namespace BidiscBohr.SupportLayers
open Bohr135.Axis Bohr135.Axis.Input
noncomputable section

/-- All 679 rows of the published terminal angle cover. -/
theorem terminal_numerics : TerminalNumerics := by
  apply terminal_of_registries
  · intro i hi
    exact ⟨gridAt i,statsAt i,verified_gridAt i hi,verified_statsAt i hi,
      verified_gapAt i hi,verified_errorAt i hi⟩
  · intro i hi hh x ρ hx h₀ hρ
    exact Difference.row_D i hi hh hx h₀ hρ

theorem page_ten_mass {H : ℂ × ℂ → ℂ} {coeff weight : ℕ → ℕ → ℂ} {θ t r : ℝ}
    (M : SignedModel H coeff weight θ t) (hθ : θ∈Original.angles) (ht : t≤1/20000)
    (hrng : 30282450/100000000 ≤ r ∧ r ≤ 30282530/100000000) :
    Summable (weightedMass (normalizedCoeff M) r) ∧
    (∑' d,weightedMass (normalizedCoeff M) r d)+t/1000≤Original.familyMaximum r/2 :=
  signed_mass_of_numerics terminal_numerics M hθ ht hrng

theorem page_ten_rectangle {H : ℂ × ℂ → ℂ} {coeff weight : ℕ → ℕ → ℂ} {θ t r : ℝ}
    (M : SignedModel H coeff weight θ t) (hθ : θ∈Original.angles) (ht : t≤1/20000)
    (hrng : 30282450/100000000 ≤ r ∧ r ≤ 30282530/100000000)
    (aH : ℕ → ℕ → ℂ) (hn : ∀ j k, ‖M.coeff j k‖=‖aH j k‖) (N : ℕ) :
    finiteMajorant (PositiveReal.withoutConstant aH) r N + t/500 ≤ Original.familyMaximum r :=
  signed_rectangle_of_numerics terminal_numerics M hθ ht hrng aH hn N

#print axioms terminal_numerics
#print axioms page_ten_mass
#print axioms page_ten_rectangle
end
end BidiscBohr.SupportLayers
