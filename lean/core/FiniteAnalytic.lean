import FinitePolynomial
import GlobalAnalytic
import Mathlib.Analysis.Normed.Group.FunctionSeries
noncomputable section
open Set Filter Optim.BohrRadius Optim.BohrRadius.PositiveReal
open scoped Topology ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Bidisc.FiniteAgler
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Closedness of the set of feasible nodal interpolation values. -/
theorem closed_values {z w : ι → ℂ} (hz : ∀ i, ‖z i‖ < 1) (hw : ∀ i, ‖w i‖ < 1) :
    IsClosed {v : ι → ℂ | rankOne 1 - rankOne v ∈ cone z w} := by
  have hc : Continuous (rankOne (ι := ι)) := by
    apply continuous_pi; intro i; apply continuous_pi; intro j
    change Continuous fun v : ι → ℂ => v i * conj (v j)
    exact (continuous_apply _).mul (Complex.continuous_conj.comp (continuous_apply _))
  exact (cone_closed hz hw).preimage (f := fun v : ι → ℂ => rankOne 1 - rankOne v) (continuous_const.sub hc)

/-- Exact finite Agler decomposition of a bounded holomorphic bidisc function
    evaluated on a radial dilation of the finite interpolation data. -/
private theorem finite_schur_dilated {f : ℂ × ℂ → ℂ} {a : ℕ → ℕ → ℂ}
    (hf : IsSchur f) (ha : HasBidiscCoefficients f a) {z w : ι → ℂ}
    (hz : ∀ i, ‖z i‖ < 1) (hw : ∀ i, ‖w i‖ < 1) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    rankOne 1 - rankOne (fun j => f ((r:ℂ)*z j,(r:ℂ)*w j)) ∈ cone z w := by
  classical
  let M (i : ℕ × ℕ) := ‖a i.1 i.2‖*(r^i.1*r^i.2)
  have rn : ‖(r:ℂ)‖ = r := by simp [Complex.norm_real,Real.norm_of_nonneg hr.le]
  have absSum : Summable M := by
    have h := (global_taylor_analytic hf.1 ha (z := (r:ℂ)) (w := (r:ℂ)) (by rwa [rn]) (by rwa [rn])).summable.norm
    simpa only [M,norm_mul,norm_pow,rn,mul_assoc] using h
  let cl : Set (ℂ × ℂ) := {p | ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1}
  let F (i : ℕ × ℕ) (p : ℂ × ℂ) := a i.1 i.2 * ((r:ℂ)*p.1)^i.1 * ((r:ℂ)*p.2)^i.2
  have hrp (y : ℂ) (hy : ‖y‖ ≤ 1) : ‖(r:ℂ)*y‖ ≤ r := by rw [norm_mul,rn]; exact mul_le_of_le_one_right hr.le hy
  have hb (i : ℕ × ℕ) (p : ℂ × ℂ) (hp : p ∈ cl) : ‖F i p‖ ≤ M i := by
    change ‖a i.1 i.2 * ((r:ℂ)*p.1)^i.1 * ((r:ℂ)*p.2)^i.2‖ ≤ _
    rw [norm_mul,norm_mul,norm_pow,norm_pow,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hrp _ hp.1) _) (pow_le_pow_left₀ (norm_nonneg _) (hrp _ hp.2) _) (by positivity) (by positivity)
  have sumF (p : ℂ × ℂ) (hp : p ∈ cl) : HasSum (fun i => F i p) (f ((r:ℂ)*p.1,(r:ℂ)*p.2)) :=
    global_taylor_analytic hf.1 ha ((hrp _ hp.1).trans_lt hr1) ((hrp _ hp.2).trans_lt hr1)
  have feasible (d : ℝ) (hd : 0 < d) :
      (fun j => f ((r:ℂ)*z j,(r:ℂ)*w j) / ((1+d:ℝ):ℂ)) ∈ {v | rankOne 1 - rankOne v ∈ cone z w} := by
    let t : ℂ := (1+d : ℝ)
    have tpos : 0 < 1+d := by linarith
    have tn : ‖t‖ = 1+d := by change ‖((1+d:ℝ):ℂ)‖ = 1+d; rw [Complex.norm_real, Real.norm_of_nonneg tpos.le]
    let v (s : Finset (ℕ × ℕ)) (j : ι) := (∑ i ∈ s, F i (z j,w j))/t
    have hvlim : Tendsto v atTop (𝓝 (fun j => f ((r:ℂ)*z j,(r:ℂ)*w j)/t)) := by
      apply tendsto_pi_nhds.mpr; intro j
      have ht : Tendsto (fun s : Finset (ℕ × ℕ) => ∑ i ∈ s, F i (z j,w j)) atTop (𝓝 (f ((r:ℂ)*z j,(r:ℂ)*w j))) := sumF (z j,w j) ⟨(hz j).le,(hw j).le⟩
      exact ht.div_const t
    have hu := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_tsum absSum hb) d hd
    apply (closed_values hz hw).mem_of_tendsto hvlim
    filter_upwards [hu] with s hs
    let c (i : ℕ × ℕ) := a i.1 i.2 * (r:ℂ)^i.1 * (r:ℂ)^i.2 / t
    have rearrange (x y : ℂ) : ∑ i ∈ s, c i*(x^i.1*y^i.2) = (∑ i ∈ s, F i (x,y))/t := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _
      simp only [F,c,mul_pow]; ring
    have bound (x y : ℂ) (hx : ‖x‖=1) (hy : ‖y‖=1) : ‖∑ i ∈ s, c i*(x^i.1*y^i.2)‖ ≤ 1 := by
      rw [rearrange,norm_div,tn,div_le_one tpos]
      have hp : (x,y) ∈ cl := ⟨hx.le,hy.le⟩
      have hdist := hs (x,y) hp
      rw [(sumF _ hp).tsum_eq] at hdist
      have hnorm := hf.2 ((r:ℂ)*x,(r:ℂ)*y) ⟨(hrp _ hx.le).trans_lt hr1,(hrp _ hy.le).trans_lt hr1⟩
      have hh := norm_le_norm_add_norm_sub' (∑ i ∈ s, F i (x,y)) (f ((r:ℂ)*x,(r:ℂ)*y))
      rw [dist_eq_norm, norm_sub_rev] at hdist
      linarith
    simpa only [rearrange] using finite_polynomial hz hw s c bound
  apply (closed_values hz hw).mem_of_tendsto (b := 𝓝[>] (0:ℝ)) (f := fun (d : ℝ) j => f ((r:ℂ)*z j,(r:ℂ)*w j) / ((1+d:ℝ):ℂ)) _ (Filter.mem_of_superset self_mem_nhdsWithin (fun _ hd => feasible _ hd))
  apply tendsto_pi_nhds.mpr; intro j
  have hh : Tendsto (fun d : ℝ => f ((r:ℂ)*z j,(r:ℂ)*w j) / ((1+d:ℝ):ℂ)) (𝓝 (0:ℝ)) _ :=
    (show ContinuousAt (fun d : ℝ => f ((r:ℂ)*z j,(r:ℂ)*w j) / ((1+d:ℝ):ℂ)) 0 by fun_prop (disch := norm_num)).tendsto
  simpa using hh.mono_left nhdsWithin_le_nhds

/-- The Schur-Agler decomposition on every finite family of nodes for any genuine
    holomorphic bidisc Schur function with its locally convergent Taylor germ. -/
theorem finite_schur_of_germ {f : ℂ × ℂ → ℂ} {a : ℕ → ℕ → ℂ}
    (hf : IsSchur f) (ha : HasBidiscCoefficients f a) {z w : ι → ℂ}
    (hz : ∀ i, ‖z i‖ < 1) (hw : ∀ i, ‖w i‖ < 1) :
    rankOne 1 - rankOne (fun j => f (z j,w j)) ∈ cone z w := by
  apply (closed_values hz hw).mem_of_tendsto (b := 𝓝[<] (1:ℝ)) (f := fun (r : ℝ) j => f ((r:ℂ)*z j,(r:ℂ)*w j))
  · apply tendsto_pi_nhds.mpr; intro j
    have hopen : IsOpen unitBidisc := (isOpen_lt (continuous_fst.norm) continuous_const).inter (isOpen_lt (continuous_snd.norm) continuous_const)
    have hcont := (hf.1.continuousOn.continuousAt (hopen.mem_nhds (show (z j,w j) ∈ unitBidisc from ⟨hz j,hw j⟩))).tendsto
    have hlim : Tendsto (fun r : ℝ => ((r:ℂ)*z j,(r:ℂ)*w j)) (𝓝[<] 1) (𝓝 (z j,w j)) := by
      have h := (show Continuous (fun r : ℝ => ((r:ℂ)*z j,(r:ℂ)*w j)) by fun_prop).continuousAt (x := 1)
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    exact hcont.comp hlim
  · filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with r hr hrp
    exact finite_schur_dilated hf ha hz hw hrp hr

#print axioms finite_schur_of_germ
end Bidisc.FiniteAgler
