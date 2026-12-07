import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
noncomputable section
namespace Bidisc.Agler
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [StarAddMonoid E]
  [StarModule ℂ E] [NormedStarGroup E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [StarAddMonoid F] [StarModule ℂ F] [NormedStarGroup F]

private theorem star_updates {n : ℕ} [DecidableEq (Fin n)] (x : Fin n → E) (i : Fin n) (z : E) :
    (fun j => star (Function.update x i z j))=Function.update (fun j => star (x j)) i (star z) := by
  funext j
  by_cases h : j=i <;> simp [h]

private def reflectTerm {n : ℕ} (M : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) F) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => E) F where
  toFun x := star (M (fun i => star (x i)))
  map_update_add' x i a b := by
    rw [star_updates,star_updates,star_updates,star_add,M.map_update_add,star_add]
  map_update_smul' x i c a := by
    rw [star_updates,star_updates,star_smul,M.map_update_smul,star_smul,star_star]
  cont := continuous_star.comp (M.cont.comp (continuous_pi (fun i => continuous_star.comp (continuous_apply i))))

private theorem reflect_bound {n : ℕ} (M : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) F) :
    ‖reflectTerm M‖≤‖M‖ := by
  apply (reflectTerm M).opNorm_le_bound (norm_nonneg M)
  intro m
  change ‖star (M (fun i => star (m i)))‖≤_
  simpa only [norm_star] using M.le_opNorm (fun i => star (m i))

/-- Schwarz reflection on complex Banach spaces carrying an isometric
conjugation, directly at the level of convergent multilinear Taylor series. -/
theorem analytic_reflect {f : E → F} {x : E} (h : AnalyticAt ℂ f (star x)) :
    AnalyticAt ℂ (fun y => star (f (star y))) x := by
  obtain ⟨s,r,hr⟩ := h
  let t : FormalMultilinearSeries ℂ E F := fun n => reflectTerm (s n)
  have major : s.radius≤t.radius := by
    unfold FormalMultilinearSeries.radius
    refine iSup_le (fun k => iSup_le (fun C => iSup_le (fun hyp => t.le_radius_of_bound C (fun n => ?_))))
    exact (mul_le_mul_of_nonneg_right (reflect_bound (s n)) (by positivity)).trans (hyp n)
  refine ⟨t,r,hr.r_le.trans major,hr.r_pos,?_⟩
  intro y hy
  have yn : ‖star y‖₊=‖y‖₊ := Subtype.ext (norm_star y)
  have hs : star y ∈ Metric.eball (0:E) r := by simpa only [mem_eball_zero_iff,enorm_eq_nnnorm,yn] using hy
  have v := (hr.hasSum hs).star
  change HasSum (fun n => star (s n fun _ => star y)) (star (f (star (x+y))))
  simpa only [star_add] using v
end Bidisc.Agler
#print axioms Bidisc.Agler.analytic_reflect
