import CircularLower
import Mathlib.Analysis.Analytic.Uniqueness
noncomputable section
open Optim.BohrRadius Optim.BohrRadius.PositiveReal Filter Set
open scoped Polynomial Topology
namespace Bidisc.CoeffGram
private theorem local_slice {H : ℂ × ℂ → ℂ} {b : ℕ → ℕ → ℂ}
    (hb : HasBidiscCoefficients H b) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    ∃ q : ℝ, 0 < q ∧ ∀ x : ℂ, ‖x‖ < q →
      HasSum (fun n => sliceCoeff b ζ n * x^n) (H (x*ζ,x)) := by
  obtain ⟨q,hq,_,hs⟩ := hb
  refine ⟨q,hq,fun x hx => ?_⟩
  have hx' : ‖x*ζ‖ < q := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hζ).trans_lt hx
  have h := hs (x*ζ) x hx' hx
  let F := fun i : ℕ × ℕ => b i.1 i.2 * (x*ζ)^i.1 * x^i.2
  have h' := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.2 h
  have hg : HasSum (fun n => ∑ jk ∈ Finset.antidiagonal n, F jk) (H (x*ζ,x)) := by
    refine h'.sigma fun n => ?_
    change HasSum (fun c : Finset.antidiagonal n => F c.val) (∑ jk ∈ Finset.antidiagonal n, F jk)
    simpa [Finset.sum_coe_sort, Finset.sum_attach] using
      hasSum_fintype (fun c : Finset.antidiagonal n => F c)
  apply hg.congr_fun
  intro n
  unfold sliceCoeff
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro jk hjk
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hjk,pow_add]
  simp only [F,mul_pow]
  ring

theorem scalar_series {g : ℂ → ℂ} {a : ℕ → ℂ} {q : ℝ} (hq : 0 < q)
    (hs : ∀ x : ℂ, ‖x‖ < q → HasSum (fun n => a n*x^n) (g x)) :
    HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
  let p := FormalMultilinearSeries.ofScalars ℂ a
  let t : NNReal := ⟨q/2,by positivity⟩
  have ht : 0 < (t : ℝ) := by change 0 < q/2; positivity
  have htq : (t:ℝ)<q := by change q/2 < q; linarith
  have absSeries : Summable (fun n => ‖a n‖*(t:ℝ)^n) := by
    have htc : ‖((t:ℝ):ℂ)‖=(t:ℝ) := by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
    have hsum := (hs ((t:ℝ):ℂ) (htc.trans_lt htq)).summable.norm
    simpa only [norm_mul,norm_pow,htc] using hsum
  have small : HasFPowerSeriesOnBall g p 0 (t:ENNReal) := by
    refine ⟨p.le_radius_of_summable ?_, ?_, ?_⟩
    · simpa only [p, FormalMultilinearSeries.ofScalars_norm] using absSeries
    · exact_mod_cast ht
    · intro y hy
      rw [Metric.eball_coe,Metric.mem_ball,dist_zero_right] at hy
      simpa only [p,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,zero_add]
        using hs y (hy.trans htq)
  exact small.hasFPowerSeriesAt

/-- Coefficients of an unconditionally convergent bidisc germ are unique,
    without assuming analyticity of the chosen extension away from the origin. -/
theorem coefficients_unique {f : ℂ × ℂ → ℂ} {a b : ℕ → ℕ → ℂ}
    (ha : HasBidiscCoefficients f a) (hb : HasBidiscCoefficients f b) : a=b := by
  have hs (ζ : ℂ) (hz : ‖ζ‖ ≤ 1) : sliceCoeff a ζ = sliceCoeff b ζ := by
    obtain ⟨r,hr,hA⟩ := local_slice ha hz
    obtain ⟨t,ht,hB⟩ := local_slice hb hz
    exact FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
      ((scalar_series hr hA).eq_formalMultilinearSeries (scalar_series ht hB))
  funext j k
  have he := Polynomial.eq_of_infinite_eval_eq (BidiscBohr.CircularLower.layer a (j+k))
    (BidiscBohr.CircularLower.layer b (j+k)) (by
      apply (infinite_of_mem_nhds (0:ℂ) (Metric.ball_mem_nhds _ (show (0:ℝ)<1 by norm_num))).mono
      intro ζ hζ
      simp only [Set.mem_setOf_eq,BidiscBohr.CircularLower.layer_eval]
      have hnorm : ‖ζ‖ < 1 := by simpa [Metric.mem_ball,dist_zero_right] using hζ
      exact congrFun (hs ζ hnorm.le) (j+k))
  simpa only [BidiscBohr.CircularLower.layer_coeff] using congrArg (fun p : ℂ[X] => p.coeff j) he

#print axioms coefficients_unique
end Bidisc.CoeffGram
