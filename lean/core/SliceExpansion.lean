import PositiveRealReduction
import FourierCarath
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! Actual local Taylor coefficients expand a bidisc-analytic function along
each radial slice throughout the unit disc. -/
noncomputable section
namespace Optim.BohrRadius.PositiveReal

def sliceCoeff (b : ℕ → ℕ → ℂ) (ζ : ℂ) (n : ℕ) : ℂ :=
  ∑ jk ∈ Finset.antidiagonal n, b jk.1 jk.2 * ζ ^ jk.1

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

/-- A complex analytic function on the unit disk which agrees locally with a
    scalar power series is represented by that same series at every point. -/
theorem extend_scalar_germ {g : ℂ → ℂ} {a : ℕ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) {q : ℝ} (hq : 0 < q)
    (hs : ∀ x : ℂ, ‖x‖ < q → HasSum (fun n => a n*x^n) (g x))
    {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n => a n*x^n) (g x) := by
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
  obtain ⟨R,hxR,hR⟩ := exists_between hx
  let R' : NNReal := ⟨R,(norm_nonneg x).trans hxR.le⟩
  have hR' : 0 < R' := by exact_mod_cast (norm_nonneg x).trans_lt hxR
  have hc : Metric.closedBall (0:ℂ) (R':ℝ) ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball hR
  have big := small.exchange_radius ((hg.mono hc).hasFPowerSeriesOnBall hR')
  have hx' : x ∈ Metric.eball (0:ℂ) (R':ENNReal) := by
    rwa [Metric.eball_coe,Metric.mem_ball,dist_zero_right]
  simpa only [p,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,zero_add] using
    big.hasSum hx'

theorem slice_hasSum {H : ℂ × ℂ → ℂ} {b : ℕ → ℕ → ℂ}
    (hH : AnalyticOn ℂ H unitBidisc) (hb : HasBidiscCoefficients H b)
    {ζ x : ℂ} (hζ : ‖ζ‖ ≤ 1) (hx : ‖x‖ < 1) :
    HasSum (fun n => sliceCoeff b ζ n * x^n) (H (x*ζ,x)) := by
  obtain ⟨q,hq,hs⟩ := local_slice hb hζ
  have map' : Set.MapsTo (fun y : ℂ => (y*ζ,y)) (Metric.ball 0 1) unitBidisc := by
    intro y hy
    rw [Metric.mem_ball,dist_zero_right] at hy
    exact ⟨by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hζ).trans_lt hy,hy⟩
  have deriv : DifferentiableOn ℂ (fun y : ℂ => H (y*ζ,y)) (Metric.ball 0 1) :=
    (hH.comp ((analyticOn_id.mul analyticOn_const).prod analyticOn_id) map').differentiableOn
  exact extend_scalar_germ deriv hq hs hx

/-- Carathéodory bound on every homogeneous slice of the actual analytic germ. -/
theorem norm_sliceCoeff_le {H : ℂ × ℂ → ℂ} {b : ℕ → ℕ → ℂ}
    (hH : Normalized H) (hb : HasBidiscCoefficients H b) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) : ‖sliceCoeff b ζ n‖ ≤ 2 := by
  apply Fourier.carath_coeff (g := sliceCoeff b ζ) ?_ ?_ hn
  · intro x hx
    have hmem : (x*ζ,x) ∈ unitBidisc :=
      ⟨by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hζ).trans_lt hx,hx⟩
    exact ⟨_,slice_hasSum hH.1 hb hζ hx,hH.2.2 _ hmem⟩
  · simp [sliceCoeff,coefficient_zero hb,hH.2.1]

#print axioms slice_hasSum
#print axioms norm_sliceCoeff_le
end Optim.BohrRadius.PositiveReal
