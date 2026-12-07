import SliceExpansion
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Algebra.BigOperators.NatAntidiagonal

namespace BidiscBohr.CircularLower

open Optim.BohrRadius Optim.BohrRadius.PositiveReal
open scoped Polynomial

noncomputable section

def layer (a : ℕ → ℕ → ℂ) (n : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range (n+1), Polynomial.monomial j (a j (n-j))

theorem layer_coeff (a : ℕ → ℕ → ℂ) (j k : ℕ) :
    (layer a (j+k)).coeff j = a j k := by
  simp [layer, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Nat.lt_succ_iff]

theorem layer_eval (a : ℕ → ℕ → ℂ) (n : ℕ) (ζ : ℂ) :
    (layer a n).eval ζ = ∑ p ∈ Finset.antidiagonal n, a p.1 p.2 * ζ^p.1 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [layer, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

/-- A uniform circular bound controls each coefficient, by the polynomial
Parseval formula and the fact that the circle average preserves bounds. -/
theorem norm_coeff_le_of_eval_le (p : ℂ[X])
    (hp : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖p.eval ζ‖ ≤ 2) (k : ℕ) : ‖p.coeff k‖ ≤ 2 := by
  have hs : ∑ i ∈ p.support, ‖p.coeff i‖ ^ 2 ≤ (4 : ℝ) := by
    rw [Polynomial.sum_sq_norm_coeff_eq_circleAverage]
    apply Real.circleAverage_mono_on_of_le_circle
    · exact ((p.continuous.norm.pow 2).continuousOn).circleIntegrable (by norm_num)
    · intro ζ hζ
      have hz : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      have h := hp ζ hz
      nlinarith [norm_nonneg (p.eval ζ)]
  by_cases hk : k ∈ p.support
  · have h := (Finset.single_le_sum (f := fun i => ‖p.coeff i‖ ^ 2)
      (fun i _ => sq_nonneg _) hk).trans hs
    nlinarith [norm_nonneg (p.coeff k)]
  · simp [Polynomial.notMem_support_iff.mp hk]

def CircularBound (a : ℕ → ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ ζ : ℂ, ‖ζ‖ = 1 →
    ‖∑ p ∈ Finset.antidiagonal n, a p.1 p.2 * ζ^p.1‖ ≤ 2

theorem individual_coeff (a : ℕ → ℕ → ℂ) (h : CircularBound a) {j k : ℕ} (hn : 0 < j+k) :
    ‖a j k‖ ≤ 2 := by
  rw [← layer_coeff a j k]
  exact norm_coeff_le_of_eval_le _ (fun ζ hζ => by rw [layer_eval]; exact h (j+k) hn ζ hζ) j

def rSixth : ℝ := 1/6

theorem finite_sixth (a : ℕ → ℕ → ℂ) (h : CircularBound a) (N : ℕ) :
    finiteMajorant (withoutConstant a) rSixth N ≤ 22/25 := by
  let t := Finset.range (N+1)
  have hr : 0 ≤ rSixth := by norm_num [rSixth]
  have hg : (∑ i ∈ t, rSixth^i) ≤ 6/5 := by
    have hm : rSixth < 1 := by norm_num [rSixth]
    have hsum := summable_geometric_of_lt_one hr hm
    have hh := hsum.sum_le_tsum t (fun i _ => pow_nonneg hr i)
    rw [tsum_geometric_of_lt_one hr hm] at hh
    norm_num [rSixth] at hh ⊢
    exact hh
  have hpoint (j k : ℕ) :
      ‖withoutConstant a j k‖ * rSixth^(j+k) + (if j=0 then (if k=0 then 2 else 0) else 0)
        ≤ 2 * rSixth^j * rSixth^k := by
    by_cases e : j=0 ∧ k=0
    · rcases e with ⟨rfl,rfl⟩
      simp [withoutConstant]
    · have hz : (if j=0 then (if k=0 then (2:ℝ) else 0) else 0) = 0 := by
        by_cases hj : j=0 <;> simp_all
      rw [hz,add_zero,withoutConstant,if_neg e,pow_add,mul_assoc]
      exact mul_le_mul_of_nonneg_right (individual_coeff a h (by omega))
        (mul_nonneg (pow_nonneg hr _) (pow_nonneg hr _))
  have hsum : finiteMajorant (withoutConstant a) rSixth N + 2 ≤
      2 * (∑ i ∈ t, rSixth^i)^2 := calc
    _ = ∑ j ∈ t, ∑ k ∈ t,
        (‖withoutConstant a j k‖ * rSixth^(j+k) + (if j=0 then (if k=0 then 2 else 0) else 0)) := by
      simp [t,finiteMajorant,Finset.sum_add_distrib,Finset.sum_ite_irrel]
    _ ≤ ∑ j ∈ t, ∑ k ∈ t, 2*rSixth^j*rSixth^k :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hpoint j k
    _ = _ := by simp only [← Finset.mul_sum,← Finset.sum_mul, sq, mul_assoc]
  have hpow := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => pow_nonneg hr i) hg 2
  nlinarith

/-- Circular estimates on normalized positive-real germs give a positive
universal lower bound for precisely the C59a Bohr radius. -/
theorem one_sixth_le_of_circular (h : ∀ (H : ℂ × ℂ → ℂ) (a : ℕ → ℕ → ℂ),
    Normalized H → HasBidiscCoefficients H a → CircularBound a) : (1/6 : ℝ) ≤ bohrRadius := by
  apply le_bohrRadius_of_positiveReal (by norm_num)
  intro H a hH ha N
  exact (finite_sixth a (h H a hH ha) N).trans (by norm_num)

theorem circular_of_normalized {H : ℂ × ℂ → ℂ} {a : ℕ → ℕ → ℂ}
    (hH : Normalized H) (ha : HasBidiscCoefficients H a) : CircularBound a := by
  intro n hn ζ hζ
  exact norm_sliceCoeff_le hH ha hζ.le hn

theorem one_sixth_le_bohrRadius : (1/6 : ℝ) ≤ bohrRadius :=
  one_sixth_le_of_circular (fun _ _ hH ha => circular_of_normalized hH ha)

#print axioms one_sixth_le_bohrRadius

end
end BidiscBohr.CircularLower
