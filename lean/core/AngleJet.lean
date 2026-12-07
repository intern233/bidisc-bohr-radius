import SymmetricAll
import ODEBounds
import C59PairBridge
import FamilyEnvelope
import Mathlib.Analysis.SpecialFunctions.Sqrt

open scoped Topology

namespace BidiscBohr

noncomputable def odeA (t : ℝ) := 1/(Real.sin t*Real.cos t)
noncomputable def odeB (n d t : ℝ) := n - d^2/(n*(Real.cos t)^2)
noncomputable def odeAprime (t : ℝ) :=
  -((Real.cos t)^2-(Real.sin t)^2)/((Real.sin t)^2*(Real.cos t)^2)
noncomputable def odeBprime (n d t : ℝ) := -2*d^2*Real.sin t/(n*(Real.cos t)^3)

theorem odeA_derivative (t : ℝ) (hs : Real.sin t ≠ 0) (hc : Real.cos t ≠ 0) :
    HasDerivAt odeA (odeAprime t) t := by
  have h := (hasDerivAt_const t (1:ℝ)).div ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t))
    (mul_ne_zero hs hc)
  convert! h using 1
  dsimp only [odeAprime,Pi.mul_apply]
  field_simp [hs,hc]
  ring

theorem odeB_derivative (n d t : ℝ) (hn : n≠0) (hc : Real.cos t ≠ 0) :
    HasDerivAt (odeB n d) (odeBprime n d t) t := by
  have h := (hasDerivAt_const t n).sub ((hasDerivAt_const t (d^2)).div
    (((Real.hasDerivAt_cos t).pow 2).const_mul n) (mul_ne_zero hn (pow_ne_zero _ hc)))
  convert! h using 1
  dsimp only [odeBprime,Pi.pow_apply]
  norm_num
  field_simp [hn,hc]

noncomputable def symDReal (j k : ℕ) (t : ℝ) :=
  -((j:ℝ)+k)*symmetricImag j k t
noncomputable def symDImag (j k : ℕ) (t : ℝ) :=
  odeB ((j:ℝ)+k) ((j:ℝ)-k) t * symmetricReal j k t + odeA t * symmetricImag j k t
noncomputable def symDDReal (j k : ℕ) (t : ℝ) :=
  -((j:ℝ)+k)*symDImag j k t
noncomputable def symDDImag (j k : ℕ) (t : ℝ) :=
  odeB ((j:ℝ)+k) ((j:ℝ)-k) t * symDReal j k t + odeA t * symDImag j k t +
  (odeBprime ((j:ℝ)+k) ((j:ℝ)-k) t * symmetricReal j k t + odeAprime t * symmetricImag j k t)

theorem symJet_first (j k : ℕ) (hn : j+k≠0) (t : ℝ)
    (hs : Real.sin t≠0) (hc : Real.cos t≠0) :
    HasDerivAt (symmetricReal j k) (symDReal j k t) t ∧
    HasDerivAt (symmetricImag j k) (symDImag j k t) t := by
  have h := symmetric_coefficients_ode j k hn t hc hs
  refine ⟨h.1, ?_⟩
  convert! h.2 using 1
  dsimp only [symDImag,odeB,odeA]
  ring

theorem symJet_second (j k : ℕ) (hn : j+k≠0) (t : ℝ)
    (hs : Real.sin t≠0) (hc : Real.cos t≠0) :
    HasDerivAt (symDReal j k) (symDDReal j k t) t ∧
    HasDerivAt (symDImag j k) (symDDImag j k t) t := by
  have h := symJet_first j k hn t hs hc
  have hN : (j:ℝ)+k≠0 := by exact_mod_cast hn
  refine ⟨h.2.const_mul (-((j:ℝ)+k)), ?_⟩
  have hb := odeB_derivative ((j:ℝ)+k) ((j:ℝ)-k) t hN hc
  have ha := odeA_derivative t hs hc
  convert! (hb.mul h.1).add (ha.mul h.2) using 1
  dsimp only [symDDImag]
  ring

/-- The manuscript's coefficient speed estimate, in squared Euclidean norm. -/
theorem symJet_speed (j k : ℕ) (hn : j+k≠0) (t : ℝ) (lo : 5/8≤t) (hi : t≤3/4) :
    (symDReal j k t)^2+(symDImag j k t)^2 ≤
      (4*((j:ℝ)+k))^2*((symmetricReal j k t)^2+(symmetricImag j k t)^2) := by
  have hN : 1 ≤ (j:ℝ)+k := by exact_mod_cast (by omega : 1 ≤ j+k)
  have hd : ((j:ℝ)-k)^2 ≤ ((j:ℝ)+k)^2 := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (Nat.cast_nonneg (α:=ℝ) k)]
  obtain ⟨hc,hs⟩ := trigonometric_enclosure lo hi
  exact ode_matrix_sq_bound _ _ _ _ _ _ hN hd hs hc

noncomputable def symMagnitude (j k : ℕ) (t : ℝ) :=
  Real.sqrt ((symmetricReal j k t)^2+(symmetricImag j k t)^2)

theorem symMagnitude_actual (j k : ℕ) (t : ℝ) :
    symMagnitude j k t = 2*‖Original.coeff t j k‖ := by
  dsimp only [symMagnitude,symmetricReal,symmetricImag]
  rw [polarModelCoeff_eq_original,Complex.norm_def,Complex.normSq_apply]
  have hu : 0 ≤ (Original.coeff t j k).re*(Original.coeff t j k).re+
      (Original.coeff t j k).im*(Original.coeff t j k).im :=
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  apply le_antisymm
  · apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    simp only [mul_pow,Real.sq_sqrt hu]
    nlinarith
  · apply Real.le_sqrt_of_sq_le
    simp only [mul_pow,Real.sq_sqrt hu]
    nlinarith

theorem symMagnitude_pos (j k : ℕ) (hn : j+k≠0) (t : ℝ)
    (hs : Real.sin t≠0) (hc : Real.cos t≠0) : 0 < symMagnitude j k t := by
  rw [symMagnitude_actual, ← polarModelCoeff_eq_original]
  exact mul_pos (by norm_num) (norm_pos_iff.mpr (symmetric_nonconstant_nonzero j k hn hc hs))

theorem symMagnitude_le_two (j k : ℕ) (t : ℝ) : symMagnitude j k t ≤ 2 := by
  rw [symMagnitude_actual]
  linarith only [Original.family_coeff_le_one t j k]

end BidiscBohr
