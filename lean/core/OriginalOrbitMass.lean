import SignedOriginalOrbit
import SignedOriginalMass
noncomputable section
namespace BidiscBohr.SupportLayers
open Bidisc.Agler Bidisc.CoeffGram Bohr135.Sector Optim.BohrRadius Original
open scoped ComplexConjugate

theorem orbit_germ_magnitudes {H : ℂ × ℂ → ℂ} {a : ℕ → ℕ → ℂ} {θ : ℝ}
    (ha : HasBidiscCoefficients H a) (ho : CenteredOrbit H θ) :
    ∀ j k, 0<j+k → ‖a j k‖=2*‖Original.coeff θ j k‖ := by
  obtain ⟨c,d,mirror,hc,hd,he⟩ := ho
  let α := (phaseUnit c hc)⁻¹
  let β := (phaseUnit d hd)⁻¹
  have hα : ‖(α:ℂ)‖=1 := by simp [α,Units.val_inv_eq_inv_val,phaseUnit_val,hc]
  have hβ : ‖(β:ℂ)‖=1 := by simp [β,Units.val_inv_eq_inv_val,phaseUnit_val,hd]
  have coord (p : ℂ × ℂ) : rotateInput α β p=(c*p.1,d*p.2) := by simp [rotateInput,α,β,phaseUnit_val]
  have rot := rotate_coefficients ha α β hα hβ
  have ctr := germ_add (germ_const 1) (germ_scale (coeff_germ θ) 2)
  let b := rotateCoeff α β a
  have hn (j k : ℕ) : ‖b j k‖=‖a j k‖ := rotate_coeff_norm _ _ hα hβ _ _ _
  have hh (j k : ℕ) (hnz : 0<j+k) : constCoeff 1 j k=0 := by
    have nz : (j,k)≠(0,0) := by
      intro e
      have j₀ : j=0 := congrArg Prod.fst e
      have k₀ : k=0 := congrArg Prod.snd e
      omega
    exact if_neg nz
  cases mirror
  · have eq := coefficients_unique (germ_congr rot (g:=fun p => 1+2*hTheta θ p) (by
      intro p hp
      simpa only [coord,Bool.false_eq_true,if_false] using he ⟨p,hp⟩)) ctr
    intro j k hk
    rw [←hn,show b j k=constCoeff 1 j k+2*Original.coeff θ j k from congrFun (congrFun eq j) k,
      hh j k hk,zero_add,norm_mul];norm_num
  · have eq := coefficients_unique (germ_congr (reflected_coefficients rot) (g:=fun p => 1+2*hTheta θ p) (by
      intro p hp
      simpa only [reflectScalar,coord,Prod.fst_star,Prod.snd_star,Complex.star_def,if_true] using he ⟨p,hp⟩)) ctr
    intro j k hk
    rw [←hn,←Complex.norm_conj (b j k),show conj (b j k)=constCoeff 1 j k+2*Original.coeff θ j k from congrFun (congrFun eq j) k,
      hh j k hk,zero_add,norm_mul];norm_num

/-- The reverse implication in the equality classification, expressed in
the original positive-real coefficient mass and true family envelope. -/
theorem original_mass_of_orbit {H : ℂ × ℂ → ℂ} {a : ℕ → ℕ → ℂ} {θ r : ℝ}
    (ha : HasBidiscCoefficients H a) (hθ : θ∈angles) (ho : CenteredOrbit H θ) (hr : r∈Set.Ioo (0:ℝ) 1) :
    (∑' n,r^n*actualMass a n)=phi r θ := by
  have hc := orbit_germ_magnitudes ha ho
  have h := (central_mass_hasSum (r:=r) (θ:=θ) hr hθ).tsum_eq
  have eq (n : ℕ) : r^n*actualMass a n=2*weightedMass (polarModelCoeff (Real.cos θ) (Real.sin θ) 0 0) r n := by
    by_cases e : n=0
    · subst n
      simp [actualMass,weightedMass,polarModelCoeff_eq_original,Original.coeff,ratCoeff]
    · rw [actualMass,if_neg e,weightedMass,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Fin.sum_univ_eq_sum_range (fun j => ‖a j (n-j)‖)]
      simp only [polarModelCoeff_eq_original]
      have fin : (∑ j ∈ Finset.range (n+1), ‖a j (n-j)‖) =
          ∑ j ∈ Finset.range (n+1), 2*‖Original.coeff θ j (n-j)‖ := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hc j (n-j) (by have := Finset.mem_range.mp hj; omega)
      rw [fin,←Finset.mul_sum]
      ring
  rw [tsum_congr eq,tsum_mul_left,h]
  ring

end BidiscBohr.SupportLayers
#print axioms BidiscBohr.SupportLayers.original_mass_of_orbit
