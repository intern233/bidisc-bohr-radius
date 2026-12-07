import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped ComplexConjugate BigOperators
namespace BidiscBohr.Support
noncomputable section

/-- The supporting functional at a coefficient a. It is zero at a=0. -/
def phasePair (a x : ℂ) : ℝ := (conj a*x).re/‖a‖
def remainder (a x : ℂ) : ℝ := ‖a-x‖-‖a‖+phasePair a x

theorem phasePair_le (a x : ℂ) : phasePair a x ≤ ‖x‖ := by
  by_cases hz : a=0
  · simp [phasePair,hz]
  · apply (div_le_iff₀ (norm_pos_iff.mpr hz)).2
    calc
      _ ≤ ‖conj a*x‖ := Complex.re_le_norm _
      _ = _ := by rw [norm_mul,Complex.norm_conj,mul_comm]

theorem remainder_linear (a x : ℂ) : remainder a x ≤ 2*‖x‖ := by
  unfold remainder
  linarith [norm_sub_le a x,phasePair_le a x]

theorem remainder_quadratic (a x : ℂ) (ha : a≠0) : remainder a x ≤ ‖x‖^2/(2*‖a‖) := by
  have he : ‖a-x‖^2 = ‖a‖^2 - 2*(conj a*x).re + ‖x‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have ht := sq_nonneg (‖a-x‖-‖a‖)
  have hp := norm_pos_iff.mpr ha
  unfold remainder phasePair
  apply (le_div_iff₀ (mul_pos (by norm_num) hp)).2
  field_simp [hp.ne']
  rw [mul_comm x (conj a)]
  nlinarith only [he,ht]

/-- The alternative bound remains valid if a layer contains a zero coefficient. -/
theorem layer_remainder_linear {ι : Type*} (I : Finset ι) (a x : ι → ℂ) {L : ℝ}
    (hL : ∑ i ∈ I, ‖x i‖ ≤ L) :
    ∑ i ∈ I, remainder (a i) (x i) ≤ 2*L := by
  calc
    _ ≤ ∑ i ∈ I, 2*‖x i‖ := Finset.sum_le_sum (fun i _ => remainder_linear _ _)
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith

theorem layer_remainder_quadratic {ι : Type*} (I : Finset ι) (a x : ι → ℂ) {m Q : ℝ}
    (hm : 0<m) (ha : ∀ i ∈ I, m≤‖a i‖) (hQ : ∑ i ∈ I, ‖x i‖^2 ≤ Q) :
    ∑ i ∈ I, remainder (a i) (x i) ≤ Q/(2*m) := by
  calc
    _ ≤ ∑ i ∈ I, ‖x i‖^2/(2*m) := by
      apply Finset.sum_le_sum
      intro i hi
      have hp := hm.trans_le (ha i hi)
      exact (remainder_quadratic _ _ (norm_pos_iff.mp hp)).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith [ha i hi]))
    _ ≤ _ := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hQ (inv_nonneg.mpr (by linarith))

/-- The truncated layers obey exactly the piecewise minimum used by the
paper, including the case m=0. -/
theorem degree_remainder {ι : Type*} (I : Finset ι) (a x : ι → ℂ) (d : ℕ) (m t t₀ : ℝ)
    (ht : 0≤t) (ht₀ : t≤t₀) (hm : 0≤m) (ha : ∀ i ∈ I, m≤‖a i‖)
    (hQ : ∑ i ∈ I, ‖x i‖^2 ≤ t^2*(d:ℝ)^4)
    (hL : ∑ i ∈ I, ‖x i‖ ≤ t*(d:ℝ)^2*Real.sqrt (d+1)) :
    ∑ i ∈ I, remainder (a i) (x i) ≤
       t*(if m=0 then 2*(d:ℝ)^2*Real.sqrt (d+1)
          else min (t₀*(d:ℝ)^4/(2*m)) (2*(d:ℝ)^2*Real.sqrt (d+1))) := by
  have hlin := layer_remainder_linear I a x hL
  have hlin' : ∑ i ∈ I, remainder (a i) (x i) ≤ t*(2*(d:ℝ)^2*Real.sqrt (d+1)) := by linarith only [hlin]
  split_ifs with ez
  · exact hlin'
  · have hp : 0<m := lt_of_le_of_ne hm (Ne.symm ez)
    rw [mul_min_of_nonneg _ _ ht]
    apply le_min _ hlin'
    have hsq : t^2≤t*t₀ := by nlinarith only [mul_nonneg ht (sub_nonneg.mpr ht₀)]
    calc
      _ ≤ t^2*(d:ℝ)^4/(2*m) := layer_remainder_quadratic I a x hp ha hQ
      _ ≤ t*t₀*(d:ℝ)^4/(2*m) := by gcongr
      _ = _ := by ring

/-- Scalar comparison once the support, actual nonlinear remainder and
two high-degree tails have been bounded. Handles both signs of the
parenthesized box loss. -/
theorem box_comparison {actual model best G D B T η t t₀ : ℝ}
    (ht : 0≤t) (ht₀ : t≤t₀) (hG : 0≤G) (hg : G≤best-model)
    (hs : actual-model ≤ t*(D+B+2*T-η))
    (hbox : t₀*(D+B+2*T-η) ≤ G) : actual≤best := by
  by_cases h : 0≤D+B+2*T-η
  · have hx := mul_le_mul_of_nonneg_right ht₀ h
    linarith
  · have hx := mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_ge h)
    linarith

#print axioms degree_remainder
#print axioms box_comparison
end
end BidiscBohr.Support
