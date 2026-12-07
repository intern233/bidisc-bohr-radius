import SignedMatrixModel
import GermCalc
noncomputable section
namespace BidiscBohr.SupportLayers
open Bidisc.Agler Bidisc.CoeffGram Bohr135.Polar Optim.BohrRadius
variable {H : ℂ × ℂ → ℂ} {coeff weight : ℕ → ℕ → ℂ} {θ t : ℝ}

def signedPolar (M : SignedModel H coeff weight θ t) :=
  polarModelCoeff (Real.cos θ) (Real.sin θ)
    (leftU (Real.cos θ) (Real.sin θ) M.v) (leftQ (Real.cos θ) (Real.sin θ) M.v)

def normalizedCoeff (M : SignedModel H coeff weight θ t) (j k : ℕ) := (M.coeff j k - constCoeff 1 j k)/2

theorem normalized_germ (M : SignedModel H coeff weight θ t) :
    HasBidiscCoefficients (fun p => (M.scalar p-1)/2) (normalizedCoeff M) := by
  have h := germ_scale (germ_add M.germ (germ_const (-1))) (1/2)
  have val : (fun p => (1/2:ℂ)*(M.scalar p+ -1))=(fun p => (M.scalar p-1)/2) := by funext p;ring
  rw [val] at h
  convert h using 1
  funext j k
  dsimp only [normalizedCoeff,constCoeff]
  split_ifs <;> ring

theorem signed_difference_germ (M : SignedModel H coeff weight θ t) :
    HasBidiscCoefficients (bidiscProduct (SC.angleU θ) (planeState M.v) (matrixDefect M))
      (fun j k => signedPolar M j k - normalizedCoeff M j k) := by
  have g := actual_signed_polar_coefficients _ _ (Real.cos_sq_add_sin_sq θ) M.v M.norm_state M.sign
  have h := germ_add g (germ_scale (normalized_germ M) (-1))
  have h' : HasBidiscCoefficients
      (fun p => leftPolarValue (Real.cos θ) (Real.sin θ) M.v p-(M.scalar p-1)/2)
      (fun j k => signedPolar M j k - normalizedCoeff M j k) := by
    simpa only [signedPolar,neg_one_mul,sub_eq_add_neg] using h
  exact germ_congr h' (fun p hp => (signed_matrix_difference M p hp).symm)

end BidiscBohr.SupportLayers
#print axioms BidiscBohr.SupportLayers.signed_difference_germ
