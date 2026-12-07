import GermUnique
import HerglotzResolvent

/-! The actual directional Taylor coefficients of a Herglotz function are
matrix coefficients of powers of the single unitary two-coordinate pencil. -/
noncomputable section
namespace Bohr135.Bootstrap
open Optim.BohrRadius Optim.BohrRadius.PositiveReal Bidisc.Agler
open scoped InnerProductSpace

theorem scalar_resolvent_layer {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {H : ℂ × ℂ → ℂ} {b : ℕ → ℕ → ℂ} (hH : Normalized H) (hb : HasBidiscCoefficients H b)
    (ζ : ℂ) (hζ : ‖ζ‖≤1) (M : A) (hM : ‖M‖≤1) (ρ : A →L[ℂ] ℂ)
    (hval : ∀ x : ℂ, ‖x‖<1 → ∃ D : Aˣ, (D:A) = 1-x • M ∧
      H (x*ζ,x)+1 = 2*ρ (↑D⁻¹:A)) (n : ℕ) (hn : 0<n) :
    sliceCoeff b ζ n = 2*ρ (M^n) := by
  let f (x : ℂ) := H (x*ζ,x)+1
  let left (j : ℕ) := sliceCoeff b ζ j + if j=0 then 1 else 0
  let right (j : ℕ) := 2*ρ (M^j)
  have hl (x : ℂ) (hx : ‖x‖<1) : HasSum (fun j => left j*x^j) (f x) := by
    have hs := (slice_hasSum hH.1 hb hζ hx).add (hasSum_ite_eq (0:ℕ) (1:ℂ))
    apply hs.congr_fun
    intro j
    by_cases hj : j=0 <;> simp [left,hj,add_mul]
  have hr (x : ℂ) (hx : ‖x‖<1) : HasSum (fun j => right j*x^j) (f x) := by
    obtain ⟨D,hD,hv⟩ := hval x hx
    change HasSum _ (H (x*ζ,x)+1)
    rw [hv]
    have hxM : ‖x • M‖ < 1 := by rw [norm_smul]; exact (mul_le_of_le_one_right (norm_nonneg _) hM).trans_lt hx
    have hsum := hasSum_geom_series_inverse (x • M) hxM
    rw [← hD,Ring.inverse_unit] at hsum
    apply ((ρ.hasSum hsum).mul_left 2).congr_fun
    intro j
    simp only [right,smul_pow,map_smul,smul_eq_mul]
    ring
  have heq := FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    ((Bidisc.CoeffGram.scalar_series (by norm_num : (0:ℝ)<1) hl).eq_formalMultilinearSeries
      (Bidisc.CoeffGram.scalar_series (by norm_num : (0:ℝ)<1) hr))
  simpa [left,right,hn.ne'] using congrFun heq n

#print axioms scalar_resolvent_layer
end Bohr135.Bootstrap
