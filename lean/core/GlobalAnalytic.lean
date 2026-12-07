import GlobalPositiveReal
/-! The full local-to-global theorem for a holomorphic function on the unit
bidisc, without any a priori assumption on the function or its coefficients. -/
noncomputable section
namespace Optim.BohrRadius.PositiveReal

private theorem bounded_analytic_coeff_bound {f : ℂ × ℂ → ℂ} {a : ℕ → ℕ → ℂ}
    (hf : AnalyticOn ℂ f unitBidisc) (ha : HasBidiscCoefficients f a)
    {K : ℝ} (hK : ∀ p ∈ unitBidisc, ‖f p‖ ≤ K) :
    ∃ M : ℝ, ∀ j k, ‖a j k‖ ≤ M := by
  have h0K := hK (0,0) (by simp [unitBidisc])
  have K0 := (norm_nonneg (f (0,0))).trans h0K
  let t : ℝ := 1/(2*K+1)
  have tpos : 0 < t := by dsimp [t]; positivity
  have tK : t*(2*K) ≤ 1 := by
    dsimp [t]; rw [one_div,← div_eq_inv_mul,div_le_one (by positivity)]; linarith
  let A : ℂ := 1-(t:ℂ)*f (0,0)
  let B : ℂ := t
  let H := fun p => A+B*f p
  have Bnorm : ‖B‖ = t := by rw [show B=(t:ℂ) from rfl,Complex.norm_real,Real.norm_of_nonneg tpos.le]
  have hn : Normalized H := by
    refine ⟨analyticOn_const.add (analyticOn_const.mul hf), ?_, ?_⟩
    · dsimp [H,A,B]; ring
    · intro p hp
      have hnorm : ‖B*(f p-f (0,0))‖ ≤ 1 := by
        rw [norm_mul,Bnorm]
        have hx := norm_sub_le (f p) (f (0,0))
        exact (mul_le_mul_of_nonneg_left (by linarith [hK p hp] : ‖f p-f (0,0)‖ ≤ 2*K) tpos.le).trans tK
      have hh : H p = 1+B*(f p-f (0,0)) := by dsimp [H,A,B]; ring
      rw [hh,Complex.add_re,Complex.one_re]
      have vv := Complex.abs_re_le_norm (B*(f p-f (0,0)))
      have nn := neg_abs_le ((B*(f p-f (0,0))).re)
      linarith
  have hcoeff := affine_coefficients ha A B
  have circ := BidiscBohr.CircularLower.circular_of_normalized hn hcoeff
  refine ⟨max ‖a 0 0‖ (2/t),?_⟩
  intro j k
  by_cases h : j = 0 ∧ k = 0
  · obtain ⟨rfl,rfl⟩ := h; exact le_max_left _ _
  · have bound := BidiscBohr.CircularLower.individual_coeff _ circ (j := j) (k := k) (by omega)
    simp only [affineCoeff,h,if_false,zero_add,norm_mul,Bnorm] at bound
    exact ((le_div_iff₀ tpos).2 (by linarith)).trans (le_max_right _ _)

/-- Any locally convergent Taylor coefficient family of a bidisc-analytic f
    converges unconditionally to f at every point of the open bidisc. -/
theorem global_taylor_analytic {f : ℂ × ℂ → ℂ} {a : ℕ → ℕ → ℂ}
    (hf : AnalyticOn ℂ f unitBidisc) (ha : HasBidiscCoefficients f a)
    {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    HasSum (fun i : ℕ × ℕ => a i.1 i.2*z^i.1*w^i.2) (f (z,w)) := by
  obtain ⟨ρ,h,hr⟩ := exists_between (max_lt hz hw)
  have hrp : 0 < ρ := (norm_nonneg z).trans_lt ((le_max_left _ _).trans_lt h)
  have ne : (ρ:ℂ) ≠ 0 := by exact_mod_cast hrp.ne'
  obtain ⟨hc,K,hK⟩ := dilate_bounded_analytic hf hrp hr
  have hc' := dilate_coefficients ha hrp hr
  obtain ⟨M,hM⟩ := bounded_analytic_coeff_bound hc hc' hK
  have inside (v : ℂ) (hv : ‖v‖<ρ) : ‖v / (ρ:ℂ)‖ < 1 := by
    rwa [norm_div,Complex.norm_real,Real.norm_of_nonneg hrp.le,div_lt_one hrp]
  have sum := global_taylor_of_bounded_coeff hc hc' hM
    (inside z ((le_max_left _ _).trans_lt h)) (inside w ((le_max_right _ _).trans_lt h))
  have den (v : ℂ) : (ρ:ℂ)*(v/(ρ:ℂ)) = v := by field_simp
  simp only [Function.comp_apply,dilate,den] at sum
  apply sum.congr_fun
  rintro ⟨j,k⟩
  simp only [dilateCoeff,pow_add,div_pow]
  field_simp

#print axioms global_taylor_analytic
end Optim.BohrRadius.PositiveReal
