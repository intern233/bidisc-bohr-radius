import CompressionPowers
import FamilyTail

/-! Turning the block-operator estimates into bounds for the coefficient layers. -/
namespace Bohr135.Bootstrap
open Finset Optim.BohrRadius.PositiveReal

/-- Newman's degree-n inequality converts a uniform scalar error on the circle
into an l¹ error in the homogeneous Taylor coefficients. -/
theorem layer_compare_of_boundary {n : ℕ} (hn : 1≤n) (f g : Fin (n+1) → ℂ)
    {M : ℝ} (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ j, (f j-g j)*z^j.val‖≤M) :
    ∑ j, ‖f j‖ ≤ (∑ j, ‖g j‖) + Real.sqrt n*M := by
  have hN := sidon_newman hn (fun j => f j-g j) M hM
  have hT : ∑ j, ‖f j‖ ≤ ∑ j, (‖g j‖+‖f j-g j‖) := by
    apply sum_le_sum
    intro j _
    linarith only [norm_sub_norm_le (f j) (g j)]
  rw [sum_add_distrib] at hT
  linarith

/-- A contractive scalar observation of the full and active-space transfer
coefficients has the 2 n² sqrt(n) t error used in the page-seven estimate. -/
theorem layer_compare_of_realization {A : Type*} [NormedRing A] [NormOneClass A]
    (P Q : A) (hp : P*P=P) (hq : Q*Q=Q) (hs : P+Q=1) (hz : Q*P=0)
    (hnP : ‖P‖≤1) (hnQ : ‖Q‖≤1) (L U : ℂ → A) (ρ : A → ℂ)
    (hρ : ∀ V, ‖ρ V‖≤‖V‖) {t : ℝ} (ht : 0≤t)
    (hblock : ∀ z : ℂ, ‖z‖ = 1 → ‖L z‖≤1 ∧ ‖U z‖≤1 ∧
      ‖Q*(L z)*P‖≤Real.sqrt (2*t) ∧ ‖P*(L z)*Q‖≤Real.sqrt (2*t) ∧ ‖P*(L z)*P-U z‖≤t)
    {n : ℕ} (hn : 1≤n) (f g : Fin (n+1) → ℂ)
    (heval : ∀ z : ℂ, ‖z‖ = 1 →
      ∑ j, (f j-g j)*z^j.val = 2*ρ (P*(L z)^n*P-(U z)^n*P)) :
    ∑ j, ‖f j‖ ≤ (∑ j, ‖g j‖) + 2*(n:ℝ)^2*Real.sqrt n*t := by
  have he (z : ℂ) (hz' : ‖z‖=1) : ‖∑ j, (f j-g j)*z^j.val‖ ≤ 2*((n:ℝ)^2*t) := by
    obtain ⟨hL,hU,hout,hin,hu⟩ := hblock z hz'
    rw [heval z hz',norm_mul]
    norm_num only [Complex.norm_ofNat]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (hρ _).trans (compare_model_power P Q (L z) (U z) hp hq hs hz hnP hnQ hL hU
      ht hout hin hu n)
  have h := layer_compare_of_boundary hn f g he
  linarith only [h]

/-- Degreewise domination of the compressed polar pair by the centered family
finishes the weighted layer-comparison hypothesis used by the bootstrap. -/
theorem weighted_layer_from_pair (θ : ℝ) (f g : (n : ℕ) → Fin (n+1) → ℂ) {t : ℝ}
    (hcomp : ∀ n, 1≤n → ∑ j, ‖f n j‖ ≤ (∑ j, ‖g n j‖) + 2*(n:ℝ)^2*Real.sqrt n*t)
    (hpair : ∀ n, 1≤n → ∑ j, ‖g n j‖ ≤ ∑ j : Fin (n+1),
      2*‖BidiscBohr.Original.coeff θ j (n-j)‖) (n : ℕ) :
    (weightQ n:ℝ)*(∑ j, ‖f n j‖) ≤ familyLayer θ n + t*momentTerm 2 n := by
  cases n with
  | zero => simp [weightQ,familyLayer,momentTerm]
  | succ n =>
    have h := hcomp (n+1) (by omega)
    have h' := hpair (n+1) (by omega)
    rw [Fin.sum_univ_eq_sum_range (fun j => 2*‖BidiscBohr.Original.coeff θ j (n+1-j)‖)] at h'
    unfold familyLayer momentTerm
    have hp := mul_le_mul_of_nonneg_left (le_trans h (add_le_add h' (le_refl _)))
      (Rat.cast_nonneg.mpr (weightQ_nonneg (n+1)))
    linarith only [hp]

#print axioms layer_compare_of_realization
#print axioms weighted_layer_from_pair
end Bohr135.Bootstrap
