import JoinedMass
import ObservationBounds
import DegreeTen
noncomputable section
open Optim.BohrRadius Bidisc.Agler
open scoped ComplexOrder ComplexConjugate
namespace Bidisc.CoeffGram

def finiteFeature {E : Type*} (v : ℕ → ℕ → E) (i : Fin 66) := v (monomial i).1 (monomial i).2
def firstModes (i : Fin 2) : Fin 66 := if i=0 then 1 else 2
def predictedRow (flip first : Bool) (i : Fin 2) :=
  orientedPrediction flip (if first then (if i=0 then predictedDiagonal else predictedOff)
    else (if i=0 then predictedOff else predictedDiagonal))

variable {H : Pt → ℂ} {a : Coeff} {K L : Bidisc.Agler.Kernel DiscData}
  [Fact K.PosSemidef] [Fact L.PosSemidef]

/-- The finite certificate's trace slack actually pairs with the same feature
coefficients that determine the two observed original unitary columns. -/
theorem JoinedFeatures.finite_slack (J₀ : JoinedFeatures H a K L)
    (Z : Matrix (Fin 66) (Fin 66) ℂ) (u : Fin 66 → ℂ) (rad : Fin 66 → ℝ) (B : ℝ)
    (h0 : a 0 0=1) (hrow : ∀ i, Z 0 i=conj (Z i 0))
    (hcol : ∀ i, Z i 0=if i=0 then -(B:ℂ)/2 else (rad i:ℂ)*u i/2)
    (hu : ∀ i : Fin 66, i≠0 → u i*conj (a (monomial i).1 (monomial i).2)=
      (‖a (monomial i).1 (monomial i).2‖:ℂ)) :
    (shiftDual (J true) Z*(featureMatrix (finiteFeature J₀.b)+featureMatrix (finiteFeature J₀.b))).trace.re+
    (shiftDual (J false) Z*(featureMatrix (finiteFeature J₀.c)+featureMatrix (finiteFeature J₀.c))).trace.re =
      B-∑ i : Fin 66, if i=0 then 0 else rad i*‖a (monomial i).1 (monomial i).2‖ := by
  have hg := finite_gram_identity (doubleGram J₀.b) (doubleGram J₀.c) a J₀.gram_eq
  have h := dual_slack (J true) (J false) Z (small (doubleGram J₀.b)) (small (doubleGram J₀.c))
    0 (fun i => a (monomial i).1 (monomial i).2) u rad B hg h0 hrow hcol hu
  rw [Complex.add_re] at h
  exact h

/-- Finite page-six observations imply mass pinning for the *same* original
state appearing in every other joined feature identity. -/
theorem JoinedFeatures.pinned_of_certificate (J : JoinedFeatures H a K L) (flip : Bool) (D₁ D₂ : Matrix (Fin 66) (Fin 66) ℂ)
    {δ : ℝ} (hd : δ<404/100000000)
    (h₁ : (D₁-(2300:ℝ)⁻¹ • observationMatrix 0 firstModes (predictedRow flip true)).PosSemidef)
    (h₂ : (D₂-(2300:ℝ)⁻¹ • observationMatrix 0 firstModes (predictedRow flip false)).PosSemidef)
    (hδ : (D₁*(featureMatrix (finiteFeature J.b)+featureMatrix (finiteFeature J.b))).trace.re+
      (D₂*(featureMatrix (finiteFeature J.c)+featureMatrix (finiteFeature J.c))).trace.re=δ) :
    414/1000<‖J.b 0 0‖^2 ∧ ‖J.b 0 0‖^2<586/1000 := by
  apply J.mass_pinning flip hd
  have bounds := two_prediction_residuals D₁ D₂ 0 firstModes (predictedRow flip true) (predictedRow flip false)
    (finiteFeature J.b) (finiteFeature J.c) h₁ h₂ hδ
  simp only [Fin.sum_univ_two] at bounds
  exact bounds

#print axioms JoinedFeatures.finite_slack
#print axioms JoinedFeatures.pinned_of_certificate
end Bidisc.CoeffGram
