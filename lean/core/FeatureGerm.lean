import C59a
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Analytic.Basic

/-! Local multivariate holomorphy supplies the bivariate coefficient family
in the public bidisc Bohr-radius statement. -/
noncomputable section
open scoped NNReal ENNReal
namespace Bidisc.FeatureGerm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A locally convergent, unconditionally summed Hilbert- or Banach-valued Taylor family. -/
def HasCoefficients (f : ℂ × ℂ → E) (a : ℕ → ℕ → E) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ z w : ℂ, ‖z‖ < r → ‖w‖ < r →
    HasSum (fun i : ℕ × ℕ => (z^i.1*w^i.2) • a i.1 i.2) (f (z,w))

private abbrev Index := Σ n : ℕ, Finset (Fin n)

private def degree (q : Index) : ℕ × ℕ := (q.2.card, q.2ᶜ.card)

private def basis {n : ℕ} (s : Finset (Fin n)) : Fin n → ℂ × ℂ :=
  s.piecewise (fun _ => (1,0)) (fun _ => (0,1))

private def entry (p : FormalMultilinearSeries ℂ (ℂ × ℂ) E) (q : Index) : E :=
  p q.1 (basis q.2)

private def term (p : FormalMultilinearSeries ℂ (ℂ × ℂ) E) (z w : ℂ) (q : Index) : E :=
  (z^(degree q).1 * w^(degree q).2) • entry p q

private theorem split (p : FormalMultilinearSeries ℂ (ℂ × ℂ) E) (z w : ℂ) (n : ℕ) :
    ∑ s : Finset (Fin n), term p z w ⟨n,s⟩ = p n (fun _ => (z,w)) := by
  classical
  have add : (fun _ : Fin n => (z,w)) = (fun _ => (z,0)) + (fun _ => (0,w)) := by
    funext i; simp
  rw [add,(p n).map_add_univ]
  apply Finset.sum_congr rfl
  intro s _
  let a := s.piecewise (fun _ => z) (fun _ => w)
  have eq : s.piecewise (fun _ => (z,0)) (fun _ => (0,w)) = fun i => a i • basis s i := by
    funext i
    by_cases hi : i ∈ s <;> simp [a,basis,Finset.piecewise,hi]
  rw [eq,(p n).map_smul_univ]
  have product : ∏ i, a i = z^s.card * w^sᶜ.card := by
    simp [a,Finset.prod_piecewise,Finset.compl_eq_univ_sdiff]
  rw [product]
  rfl

private theorem bound (p : FormalMultilinearSeries ℂ (ℂ × ℂ) E) (z w : ℂ)
    (R : ℝ) (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) (q : Index) :
    ‖term p z w q‖ ≤ ‖p q.1‖*R^q.1 := by
  classical
  have norms (j : Fin q.1) : ‖basis q.2 j‖ = 1 := by
    by_cases hj : j ∈ q.2 <;> simp [basis,Finset.piecewise,hj,Prod.norm_def]
  have e : ‖entry p q‖ ≤ ‖p q.1‖ := by simpa only [entry,norms,Finset.prod_const_one,mul_one] using (p q.1).le_opNorm (basis q.2)
  have cardinal : (degree q).1 + (degree q).2 = q.1 := by
    simpa only [degree,Fintype.card_fin] using q.2.card_add_card_compl
  have hR := (norm_nonneg z).trans hz
  have hpow : R^q.1 = R^(degree q).1 * R^(degree q).2 := by rw [← pow_add,cardinal]
  rw [term,norm_smul,norm_mul,norm_pow,norm_pow,hpow]
  rw [mul_comm ‖p q.1‖]
  exact mul_le_mul_of_nonneg (mul_le_mul_of_nonneg (pow_le_pow_left₀ (norm_nonneg z) hz _)
    (pow_le_pow_left₀ (norm_nonneg w) hw _) (by positivity) (by positivity)) e (by positivity) (by positivity)

private theorem summable_term (p : FormalMultilinearSeries ℂ (ℂ × ℂ) E) (t : ℝ≥0)
    (ht : (t : ℝ≥0∞) < p.radius) (z w : ℂ) (hz : ‖z‖ ≤ (t:ℝ)/2) (hw : ‖w‖ ≤ (t:ℝ)/2) :
    Summable (term p z w) := by
  classical
  let major (q : Index) := ‖p q.1‖ * ((t:ℝ)/2)^q.1
  apply Summable.of_norm_bounded (g := major) _ (bound p z w _ hz hw)
  apply (summable_sigma_of_nonneg (f := major) (fun q => by dsimp [major]; positivity)).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  apply (p.summable_norm_mul_pow ht).congr
  intro n
  change ‖p n‖ * (t:ℝ)^n = ∑' _s : Finset (Fin n), ‖p n‖ * ((t:ℝ)/2)^n
  rw [tsum_fintype]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_finset,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,div_pow]
  field_simp

/-- A complex-analytic germ in two complex coordinates always possesses
an unconditionally convergent Taylor family indexed by pairs of naturals. -/
theorem exists_coefficients {f : ℂ × ℂ → E} (hf : AnalyticAt ℂ f (0,0)) :
    ∃ a, HasCoefficients f a := by
  classical
  obtain ⟨p,r,h⟩ := hf
  obtain ⟨t,ht,ht'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h.r_pos
  have ht0 : (0:ℝ) < t := by exact_mod_cast (ENNReal.coe_pos.mp ht)
  let a (j k : ℕ) := ∑' q : degree ⁻¹' {(j,k)}, entry p q.val
  refine ⟨a,min 1 ((t:ℝ)/2),lt_min zero_lt_one (by positivity),min_le_left _ _,?_⟩
  intro z w hz hw
  have zt := hz.trans_le (min_le_right _ _)
  have wt := hw.trans_le (min_le_right _ _)
  have htz : ‖(z,w)‖ < (t:ℝ) := by rw [Prod.norm_def]; apply max_lt <;> linarith
  have hin : (z,w) ∈ Metric.eball (0,0) r := by
    apply Metric.eball_subset_eball ht'.le
    rwa [Metric.eball_coe,Metric.mem_ball,show (0,0) = (0:ℂ × ℂ) by rfl,dist_zero_right]
  have horig := h.hasSum hin
  change HasSum (fun n => p n (fun _ => (z,w))) (f ((0,0)+(z,w))) at horig
  rw [show (0,0) + (z,w) = (z,w) by ext <;> simp] at horig
  have hs := summable_term p t (ht'.trans_le h.r_le) z w zt.le wt.le
  have sum : HasSum (term p z w) (f (z,w)) := by
    apply HasSum.sigma_of_hasSum horig _ hs
    intro n
    rw [← split p z w n]
    exact hasSum_fintype _
  apply (sum.tsum_fiberwise degree).congr_fun
  intro i
  have eq (q : degree ⁻¹' {i}) :
      term p z w q.val = (z^i.1*w^i.2) • entry p q.val := by
    simp only [term,show degree q.val = i from q.property]
  simp only [eq,tsum_const_smul'']
  rfl

#print axioms exists_coefficients
end Bidisc.FeatureGerm
