import SignedMassStability
import JoinedLocalization
noncomputable section
namespace BidiscBohr.SupportLayers
open Bidisc.Agler Bidisc.CoeffGram Bohr135.Sector Optim.BohrRadius Optim.BohrRadius.PositiveReal ContinuousLinearMap
open scoped InnerProductSpace
variable {H : ℂ × ℂ → ℂ} {coeff weight : ℕ → ℕ → ℂ} {θ t : ℝ}

theorem signed_scalar_zero (M : SignedModel H coeff weight θ t) : M.scalar 0=1 := by
  obtain ⟨_,_,R,hR,h⟩ := M.transfer baseNode
  change (R:PlaneEnd)=1-discPencil 0*M.W 0 at hR
  rw [discPencil_zero,zero_mul,sub_zero] at hR
  have e : R=1 := Units.ext hR
  change M.scalar 0+1=2*⟪M.v,(↑R⁻¹:PlaneEnd) M.v⟫_ℂ at h
  rw [e,inv_one,Units.val_one,one_apply_eq_self,inner_self_eq_norm_sq_to_K,M.norm_state] at h
  norm_num at h
  linear_combination h

theorem signed_original_mass (M : SignedModel H coeff weight θ t) {a : ℕ → ℕ → ℂ}
    (hn : ∀ j k, ‖M.coeff j k‖=‖a j k‖) (r : ℝ) :
    (∑' n,r^n*actualMass a n)=2*signedMass M r := by
  rw [signedMass,←tsum_mul_left]
  apply tsum_congr
  intro n
  by_cases hz : n=0
  · subst n
    have m : M.coeff 0 0=1 := (coefficient_zero M.germ).trans (signed_scalar_zero M)
    simp [actualMass,weightedMass,normalizedCoeff,constCoeff,m]
  · have eq (j : ℕ) (hj : j∈Finset.range (n+1)) : ‖a j (n-j)‖=2*‖normalizedCoeff M j (n-j)‖ := by
      have nz : (j,n-j)≠(0,0) := by
        intro e
        have j₀ : j=0 := congrArg Prod.fst e
        have k₀ : n-j=0 := congrArg Prod.snd e
        omega
      rw [←hn,normalizedCoeff,constCoeff,if_neg nz,sub_zero,norm_div]
      norm_num <;> ring
    rw [actualMass,if_neg hz,weightedMass,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Fin.sum_univ_eq_sum_range (fun j => ‖a j (n-j)‖),Finset.sum_congr rfl eq,←Finset.mul_sum]
    ring

end BidiscBohr.SupportLayers
#print axioms BidiscBohr.SupportLayers.signed_original_mass
