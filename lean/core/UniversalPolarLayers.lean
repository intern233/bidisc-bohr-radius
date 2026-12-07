import PolarRotation
import JoinedDirections
import ActiveMoments

noncomputable section
namespace Bohr135.Polar
open Finset Bidisc.Agler Optim.BohrRadius.PositiveReal Bohr135.Bootstrap BidiscBohr
open scoped InnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private theorem fin_slice (a : ℕ → ℕ → ℂ) (z : ℂ) (n : ℕ) :
    ∑ j : Fin (n+1), a j (n-j)*z^j.val = sliceCoeff a z n := by
  rw [Fin.sum_univ_eq_sum_range (fun j => a j (n-j)*z^j)]
  unfold sliceCoeff
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private theorem rotated_layer (d : ArrayC) (α β z : ℂ) (n : ℕ) :
    ∑ j : Fin (n+1), (2*d j (n-j)*α^j.val*β^(n-j.val))*z^j.val =
      2*layer d (α*z) (β*1) n := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (2*d j (n-j)*α^j*β^(n-j))*z^j)]
  unfold layer
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [mul_pow,mul_one]
  ring

/-- For every genuine polar unitary, one angle simultaneously dominates all
Taylor layers of the full model, up to the explicit true polar trace loss. -/
theorem universal_polar_layers (W : SumSpace E F ≃ₗᵢ[ℂ] SumSpace E F)
    (J : Plane →ₗᵢ[ℂ] SumSpace E F)
    (hJ : ∀ z w : ℂ, ∀ x : Plane, pencil z w (J x)=J (pencil z w x))
    (U : Plane ≃ₗᵢ[ℂ] Plane) {t : ℝ} (ht : 0≤t)
    (hT : ‖compression W J-U.toContinuousLinearEquiv.toContinuousLinearMap‖≤t)
    (v : Plane) (hv : ‖v‖=1) (a : ℕ → ℕ → ℂ)
    (hF : ∀ ζ : ℂ, ‖ζ‖=1 → ∀ n : ℕ, 0<n →
      sliceCoeff a ζ n=2*⟪J v,(((W.toContinuousLinearEquiv.toContinuousLinearMap*
        pencil (E:=E) (F:=F) ζ 1)^n) : SumSpace E F →L[ℂ] SumSpace E F) (J v)⟫_ℂ) :
    ∃ θ∈Original.angles, ∀ n : ℕ, (weightQ n:ℝ)*(∑ j : Fin (n+1), ‖a j (n-j)‖)
        ≤ familyLayer θ n+t*momentTerm 2 n := by
  obtain ⟨θ,α,β,k,hθ₀,hθ₁,hα,hβ,hk,_,_,hgauge⟩ := unitary_gauge_moments U v
  let c := Real.cos θ
  let s := Real.sin θ
  have hcs : c^2+s^2=1 := Real.cos_sq_add_sin_sq θ
  have hvk : ‖k‖=1 := hk.trans hv
  have hn : ‖k.fst‖^2+‖k.snd‖^2=1 := by rw [← WithLp.prod_norm_sq_eq_of_L2,hvk]; norm_num
  let d := observedCoeff c s k.fst k.snd
  let g (n : ℕ) (j : Fin (n+1)) := 2*d j (n-j)*α^j.val*β^(n-j.val)
  let f (n : ℕ) (j : Fin (n+1)) := a j (n-j)
  have H (n : ℕ) (hn' : 1≤n) : ∑ j, ‖f n j‖ ≤ (∑ j, ‖g n j‖)+2*(n:ℝ)^2*Real.sqrt n*t := by
    have h := layer_compare_of_boundary hn' (f n) (g n) (M:=2*(n:ℝ)^2*t) (by
      intro z hz
      have diff : ∑ j, (f n j-g n j)*z^j.val =
          (∑ j,f n j*z^j.val) - ∑ j,g n j*z^j.val := by simp only [sub_mul,sum_sub_distrib]
      rw [diff]
      change ‖(∑ j : Fin (n+1),a j (n-j)*z^j.val)-
        ∑ j : Fin (n+1),(2*d j (n-j)*α^j.val*β^(n-j.val))*z^j.val‖≤_
      rw [fin_slice,rotated_layer,hF z hz n hn',← rotation_moments c s hcs _ _ k hvk n hn']
      dsimp only [rotStep,c,s]
      rw [← hgauge z 1 n]
      exact active_moment_bound W J hJ U ht hT v hv.le z hz.le n)
    linarith only [h]
  have hp (n : ℕ) (_ : 1≤n) : ∑ j, ‖g n j‖≤∑ j : Fin (n+1), 2*‖Original.coeff θ j (n-j)‖ := by
    have h := bloch_identity c s hcs k.fst k.snd hn
    apply actual_polar_domination θ (u c s k.fst k.snd) (q c s k.fst k.snd)
      (by nlinarith only [h,sq_nonneg (cross k.fst k.snd).im]) n (g n)
    intro j
    simp [g,d,norm_mul,norm_pow,hα,hβ,observed_coeff_norm c s hcs _ _ hn,c,s]
  exact ⟨θ,⟨hθ₀,hθ₁⟩,weighted_layer_from_pair θ f g H hp⟩

#print axioms universal_polar_layers
end Bohr135.Polar
