import DirectionsActual
import JointActive
import C59PairBridge
import JoinedFeatures

noncomputable section
namespace Bohr135.Bootstrap
open Bidisc.Agler Optim.BohrRadius Optim.BohrRadius.PositiveReal
open scoped InnerProductSpace

/-- All directional coefficients of the original function are observed in the
same padded colligation that supplies the analytic Gram residuals. -/
theorem joined_directional_moment {H : ℂ × ℂ → ℂ} {b : ℕ → ℕ → ℂ}
    (hH : Normalized H) (hb : HasBidiscCoefficients H b)
    (K L : Kernel DiscData) [Fact K.PosSemidef] [Fact L.PosSemidef]
    (o : DiscData) (U : DoubleState K L ≃ₗᵢ[ℂ] DoubleState K L)
    (hval : ∀ i : DiscData, H i+1=2*⟪state K L o,state K L i⟫_ℂ)
    (hU : ∀ i : DiscData, U (WithLp.toLp 2 (variableState (fun p : DiscData => p.val.1)
      (fun p : DiscData => p.val.2) K L i,(0:State K L))) =
        WithLp.toLp 2 (state K L i-state K L o,0))
    (ζ : ℂ) (hζ : ‖ζ‖≤1) (n : ℕ) (hn : 0<n) :
    sliceCoeff b ζ n =
      2*⟪pad (kernelVector K L o),((paddedStep U ζ 1)^n) (pad (kernelVector K L o))⟫_ℂ := by
  rw [pad_mixed_moments]
  exact directional_coefficient_of_model hH hb K L U (kernelVector K L o)
    (given_unitary_resolvent o U hval hU) ζ hζ n hn

open Bidisc.CoeffGram
theorem joined_taylor_moment {H : Pt → ℂ} {a : Coeff} (hH : Normalized H)
    (ha : HasBidiscCoefficients H a) {K L : Kernel DiscData} [Fact K.PosSemidef] [Fact L.PosSemidef]
    (J : JoinedFeatures H a K L) (ζ : ℂ) (hζ : ‖ζ‖≤1) (n : ℕ) (hn : 0<n) :
    sliceCoeff a ζ n = 2*⟪pad (kernelVector K L baseNode),
      ((paddedStep J.U ζ 1)^n) (pad (kernelVector K L baseNode))⟫_ℂ :=
  joined_directional_moment hH ha K L baseNode J.U J.values J.state_eq ζ hζ n hn

open Finset BidiscBohr

/-- Phases in a normalized polar coefficient are allowed as long as its
modulus is preserved; pairwise symmetrization controls the entire layer. -/
theorem actual_polar_domination (θ u q : ℝ) (hd : u^2+q^2≤1) (n : ℕ)
    (b : Fin (n+1) → ℂ)
    (hb : ∀ j, ‖b j‖=2*‖polarModelCoeff (Real.cos θ) (Real.sin θ) u q j (n-j)‖) :
    (∑ j, ‖b j‖)≤ ∑ j : Fin (n+1), 2*‖Original.coeff θ j (n-j)‖ := by
  have h := polarModel_layer_domination (Real.cos θ) (Real.sin θ) u q
    (Real.cos_sq_add_sin_sq θ) hd n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [polarModelCoeff_eq_original] at h
  simp only [hb,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Fin.sum_univ_eq_sum_range (fun j => ‖polarModelCoeff (Real.cos θ) (Real.sin θ) u q j (n-j)‖),
      Fin.sum_univ_eq_sum_range (fun j => ‖Original.coeff θ j (n-j)‖)]
  exact h

#print axioms joined_taylor_moment
#print axioms actual_polar_domination
end Bohr135.Bootstrap
