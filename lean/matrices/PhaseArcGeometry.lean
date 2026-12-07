import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace BidiscBohr.Certificate

/-- Unit-circle parametrization with half-angle coordinate t. -/
noncomputable def phasePoint (t : ℝ) : ℂ :=
  ⟨(1-t*t)/(1+t*t), 2*t/(1+t*t)⟩

/-- Tangent-line intersection of phasePoint a and phasePoint b. -/
noncomputable def tangentVertex (a b : ℝ) : ℂ :=
  ⟨(1-a*b)/(1+a*b), (a+b)/(1+a*b)⟩

/-- The three weights permit the same certificate to be used after quadrant
rotation or conjugation, both of which are real-linear. -/
def TriangleBlend (x p v q : ℂ) : Prop :=
  ∃ l m r : ℝ, 0 ≤ l ∧ 0 ≤ m ∧ 0 ≤ r ∧ l+m+r=1 ∧ x=l • p + m • v + r • q

theorem phasePoint_normSq (t : ℝ) : (phasePoint t).normSq = 1 := by
  have hd : 0 < 1+t*t := by nlinarith [sq_nonneg t]
  simp only [phasePoint, Complex.normSq_apply]
  field_simp
  nlinarith

theorem phasePoint_interpolated (a b s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    TriangleBlend (phasePoint ((1-s)*a+s*b)) (phasePoint a) (tangentVertex a b)
      (phasePoint b) := by
  let t := (1-s)*a + s*b
  let d := 1+t*t
  have hd : 0 < d := by dsimp [d]; nlinarith [sq_nonneg t]
  have hA : 0 < 1+a*a := by nlinarith [sq_nonneg a]
  have hB : 0 < 1+b*b := by nlinarith [sq_nonneg b]
  have hM : 0 < 1+a*b := by positivity
  refine ⟨(1-s)^2*(1+a*a)/d, 2*s*(1-s)*(1+a*b)/d, s^2*(1+b*b)/d,
    by positivity, ?_, by positivity, ?_, ?_⟩
  · apply div_nonneg _ hd.le
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs) (sub_nonneg.mpr hs')) hM.le
  · field_simp [hd.ne']
    dsimp [d,t]
    ring
  · change phasePoint t = _
    apply Complex.ext
    · simp only [phasePoint, tangentVertex, Complex.add_re, Complex.smul_re, smul_eq_mul]
      field_simp [hd.ne', hA.ne', hB.ne', hM.ne', show 1+t*t≠0 from hd.ne']
      dsimp [d,t]
      ring
    · simp only [phasePoint, tangentVertex, Complex.add_im, Complex.smul_im, smul_eq_mul]
      field_simp [hd.ne', hA.ne', hB.ne', hM.ne', show 1+t*t≠0 from hd.ne']
      dsimp [d,t]
      ring

theorem phasePoint_between {a b t : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hlt : a ≤ t) (hut : t ≤ b) :
    TriangleBlend (phasePoint t) (phasePoint a) (tangentVertex a b) (phasePoint b) := by
  have hp : 0 < b-a := sub_pos.mpr hab
  let s := (t-a)/(b-a)
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hlt) hp.le
  have hs' : s ≤ 1 := (div_le_one hp).mpr (by linarith)
  have he : (1-s)*a+s*b=t := by dsimp [s]; field_simp; ring
  rw [← he]
  exact phasePoint_interpolated a b s ha (ha.trans hab.le) hs hs'

theorem TriangleBlend.linear_map {x p v q : ℂ} (h : TriangleBlend x p v q) (L : ℂ →ₗ[ℝ] ℂ) :
    TriangleBlend (L x) (L p) (L v) (L q) := by
  obtain ⟨l,m,r,hl,hm,hr,hs,h⟩ := h
  exact ⟨l,m,r,hl,hm,hr,hs,by simp only [h,map_add,map_smul]⟩

end BidiscBohr.Certificate
