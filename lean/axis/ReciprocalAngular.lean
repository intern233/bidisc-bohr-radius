import RotationIdentity
import RotationBounds
import CompressionPowers
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace Bohr135.Axis
open BidiscBohr
theorem reciprocal_norm (j k : ℕ) (θ : ℝ) : |reciprocalCoeff (Real.cos θ) j k|≤1 := by
  cases j with
  | zero => simpa [reciprocalCoeff,abs_pow] using pow_le_one₀ (abs_nonneg (Real.cos θ)) (Real.abs_cos_le_one θ) (n:=k)
  | succ j =>
    cases k with
    | zero => simpa [reciprocalCoeff,abs_pow] using pow_le_one₀ (abs_nonneg (Real.cos θ)) (Real.abs_cos_le_one θ) (n:=j+1)
    | succ k =>
      have h := rotation_coeff_norm (j+1) (k+1) (by omega) (by omega) θ (k+1)
      rw [rotation_reciprocal _ _ (by omega) (by omega),Complex.norm_real,Real.norm_eq_abs] at h
      exact h

theorem reciprocal_halfAngle (j k : ℕ) (a b : ℝ) :
    |reciprocalCoeff (Real.cos (2*Real.arctan a)) j k-reciprocalCoeff (Real.cos (2*Real.arctan b)) j k|
      ≤ 2*((j:ℝ)+k)*|a-b| := by
  have ax (n : ℕ) : |Real.cos (2*Real.arctan a)^n-Real.cos (2*Real.arctan b)^n|≤2*(n:ℝ)*|a-b| := by
    have hdist := (Real.abs_cos_sub_cos_le (2*Real.arctan a) (2*Real.arctan b)).trans (two_arctan_lipschitz a b)
    have hh := Bohr135.Bootstrap.contraction_pow_sub (Real.cos (2*Real.arctan a)) (Real.cos (2*Real.arctan b))
      (by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _) (by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
      (by simpa [Real.norm_eq_abs] using hdist) n
    rw [Real.norm_eq_abs] at hh
    linarith only [hh]
  cases j with
  | zero => simpa [reciprocalCoeff] using ax k
  | succ j =>
    cases k with
    | zero => simpa [reciprocalCoeff] using ax (j+1)
    | succ k =>
      have h := rotation_coeff_halfAngle (j+1) (k+1) (by omega) (by omega) a b (k+1)
      rw [rotation_reciprocal _ _ (by omega) (by omega),rotation_reciprocal _ _ (by omega) (by omega),
        ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
      linarith only [h]

#print axioms reciprocal_norm
#print axioms reciprocal_halfAngle
end Bohr135.Axis
