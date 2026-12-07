import JoinedLocalization

noncomputable section
set_option maxHeartbeats 2400000
open Optim.BohrRadius Optim.BohrRadius.PositiveReal Bidisc.Agler
open scoped ComplexOrder ComplexConjugate InnerProductSpace
namespace Bohr135.Sector
open Bidisc.CoeffGram Bohr135.Bootstrap

/-- The complete degree-ten-to-trace localization for an arbitrary actual
normalized positive-real bidisc germ. Only finite dual input remains. -/
theorem winner_polar_of_finite {H : Pt → ℂ} {a : Coeff} (hH : Normalized H) (ha : HasBidiscCoefficients H a)
    (flip : Bool) (Z : Matrix (Fin 66) (Fin 66) ℂ) (u : Fin 66 → ℂ) (rad : Fin 66 → ℝ) (B : ℝ)
    (hrow : ∀ i, Z 0 i=conj (Z i 0))
    (hcol : ∀ i, Z i 0=if i=0 then -(B:ℂ)/2 else (rad i:ℂ)*u i/2)
    (hu : ∀ i : Fin 66, i≠0 → u i*conj (a (monomial i).1 (monomial i).2)=
      (‖a (monomial i).1 (monomial i).2‖:ℂ))
    (hgap : B-(∑ i : Fin 66, if i=0 then 0 else rad i*‖a (monomial i).1 (monomial i).2‖)=trueSlack a)
    (hwin : 1≤∑' n, (radiusQ:ℝ)^n*actualMass a n)
    (hD : ∀ t : Bool, (shiftDual (Bidisc.CoeffGram.J t) Z).PosSemidef)
    (hpred : ∀ t : Bool, (shiftDual (Bidisc.CoeffGram.J t) Z-(2300:ℝ)⁻¹ • observationMatrix 0 firstModes (predictedRow flip t)).PosSemidef)
    (hproj : ∀ t : Bool, ((shiftDual (Bidisc.CoeffGram.J t) Z).submatrix ((↑) : {i : Fin 66 // i≠0} → Fin 66)
      ((↑) : {i : Fin 66 // i≠0} → Fin 66) - (7/2000:ℝ) • modeSelector activeMode).PosSemidef) :
    ∃ (K L : Bidisc.Agler.Kernel DiscData) (hK : Fact K.PosSemidef) (hL : Fact L.PosSemidef),
      letI := hK
      letI := hL
      ∃ J₀ : JoinedFeatures H a K L, StrongPolar J₀ := by
  have hd : trueSlack a<404/100000000 :=
    winning_slack (actualMass_nonneg a) (actualMass_le hH ha) hwin
  obtain ⟨K,L,hK,hL,J₀,h⟩ := normalized_polar_of_finite hH ha flip Z u rad B
    (trueSlack a) hrow hcol hu hgap hd hD hpred hproj
  let _ := hK
  let _ := hL
  exact ⟨K,L,hK,hL,J₀,joined_localize hH ha J₀ h hwin⟩

#print axioms winner_polar_of_finite
end Bohr135.Sector
