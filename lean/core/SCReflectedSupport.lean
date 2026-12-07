import SCInversion
import SupportPairing
open MeasureTheory Matrix Optim.BohrRadius Optim.BohrRadius.PositiveReal
open scoped ComplexOrder ComplexConjugate
namespace BidiscBohr.SC
open TorusCertificate Support
noncomputable section
variable {F : ℂ × ℂ → M} {a : Fin 2 → Fin 2 → ℕ → ℕ → ℂ}
variable (hF : ∀ i j, AnalyticOn ℂ (fun p => F p i j) unitBidisc)
variable (ha : ∀ i j, HasBidiscCoefficients (fun p => F p i j) (a i j))
variable {σ : ℝ} (h₀ : 0≤σ) (h₁ : σ<1)
include hF ha h₀ h₁
theorem unitChar_mixed_correction :
    (∫ x : Torus 1, pairing (mixedSymbol (unitChar x.1) (unitChar x.2)) (density F σ x) ∂probability 1)=0 :=
 reflected_mixed_symbol_integral (density_continuous hF ha h₀ h₁) (density_mixed hF ha h₀ h₁)

theorem unitChar_truncated_support (r : ℝ)
    (hr : (30282450:ℝ)/100000000≤r ∧ r≤(30282530:ℝ)/100000000)
    (hpos : ∀ p∈unitBidisc, (F p+(F p).conjTranspose).PosSemidef) :
    (53919/1000000:ℝ)*(∫ x : Torus 1, (density F σ x).trace.re ∂probability 1) ≤
      ∫ x : Torus 1, pairing (truncatedSymbol referenceProduct r (unitChar x.1) (unitChar x.2)) (density F σ x) ∂probability 1 := by
  simpa only [unitChar,unit1_reflect,unit2_reflect] using
    radial_truncated_support_at (T:=1) hF ha h₀ h₁ Neg.neg continuous_neg
      (by simpa only [unit1_reflect,unit2_reflect,unitChar] using unitChar_mixed_correction hF ha h₀ h₁) r hr hpos

#print axioms unitChar_truncated_support
end
end BidiscBohr.SC
