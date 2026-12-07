import SliceExpansion
/-! Global expansion of a bounded-coefficient analytic bidisc germ.
Absolute summability allows us to identify the ungrouped rectangular
Taylor sum with the radial one-dimensional expansion. -/
noncomputable section
namespace Optim.BohrRadius.PositiveReal

private theorem summable_of_bounded {b : ℕ → ℕ → ℂ} {M : ℝ}
    (hM : ∀ j k, ‖b j k‖ ≤ M) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    Summable (fun i : ℕ × ℕ => b i.1 i.2*z^i.1*w^i.2) := by
  have sz : Summable (fun j : ℕ => ‖(‖z‖ : ℝ)^j‖) := by
    simpa only [norm_pow,norm_norm] using summable_geometric_of_lt_one (norm_nonneg z) hz
  have sw : Summable (fun k : ℕ => ‖(‖w‖ : ℝ)^k‖) := by
    simpa only [norm_pow,norm_norm] using summable_geometric_of_lt_one (norm_nonneg w) hw
  apply Summable.of_norm_bounded (g := fun i : ℕ × ℕ => M*(‖z‖^i.1*‖w‖^i.2))
      ((summable_mul_of_summable_norm sz sw).mul_left M)
  intro i
  simp only [norm_mul,norm_pow]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (hM i.1 i.2) (by positivity)

private theorem degree_group {b : ℕ → ℕ → ℂ} {ζ x v : ℂ}
    (h : HasSum (fun i : ℕ × ℕ => b i.1 i.2*(x*ζ)^i.1*x^i.2) v) :
    HasSum (fun n => sliceCoeff b ζ n * x^n) v := by
  let F := fun i : ℕ × ℕ => b i.1 i.2*(x*ζ)^i.1*x^i.2
  have h' := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.2 h
  have regroup : HasSum (fun n => ∑ jk ∈ Finset.antidiagonal n, F jk) v := by
    refine h'.sigma fun n => ?_
    change HasSum (fun c : Finset.antidiagonal n => F c.val) (∑ jk ∈ Finset.antidiagonal n, F jk)
    simpa [Finset.sum_coe_sort, Finset.sum_attach] using hasSum_fintype (fun c : Finset.antidiagonal n => F c)
  apply regroup.congr_fun
  intro n
  rw [sliceCoeff,Finset.sum_mul]
  refine Finset.sum_congr rfl fun jk hjk => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hjk,pow_add]
  simp only [F,mul_pow]
  ring

private theorem global_at_slice {H : ℂ × ℂ → ℂ} {b : ℕ → ℕ → ℂ}
    (hH : AnalyticOn ℂ H unitBidisc) (hb : HasBidiscCoefficients H b)
    {M : ℝ} (hM : ∀ j k, ‖b j k‖ ≤ M) {z w : ℂ} (hzw : ‖z‖ ≤ ‖w‖) (hw : ‖w‖ < 1) :
    HasSum (fun i : ℕ × ℕ => b i.1 i.2*z^i.1*w^i.2) (H (z,w)) := by
  by_cases h0 : w=0
  · subst w
    have zz : z=0 := norm_eq_zero.mp (le_antisymm (by simpa using hzw) (norm_nonneg _))
    subst z
    obtain ⟨ρ,hρ,_,h⟩ := hb
    exact h 0 0 (by simpa using hρ) (by simpa using hρ)
  let ζ := z/w
  have hζ : ‖ζ‖ ≤ 1 := by
    rw [show ζ=z/w from rfl,norm_div,div_le_one (norm_pos_iff.mpr h0)]; exact hzw
  have ident : w*ζ=z := by dsimp [ζ]; field_simp
  have s := (summable_of_bounded hM (hzw.trans_lt hw) hw).hasSum
  have g := degree_group (x := w) (ζ := ζ) (by simpa only [ident] using s)
  have eqv := g.unique (slice_hasSum hH hb hζ hw)
  rw [ident] at eqv
  rwa [← eqv]

theorem global_taylor_of_bounded_coeff {H : ℂ × ℂ → ℂ} {b : ℕ → ℕ → ℂ}
    (hH : AnalyticOn ℂ H unitBidisc) (hb : HasBidiscCoefficients H b)
    {M : ℝ} (hM : ∀ j k, ‖b j k‖ ≤ M) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    HasSum (fun i : ℕ × ℕ => b i.1 i.2*z^i.1*w^i.2) (H (z,w)) := by
  rcases le_total ‖z‖ ‖w‖ with le | le
  · exact global_at_slice hH hb hM le hw
  · let rev := fun p : ℂ × ℂ => (p.2,p.1)
    have analytic : AnalyticOn ℂ (H ∘ rev) unitBidisc :=
      hH.comp (analyticOn_snd.prod analyticOn_fst) (fun p hp => ⟨hp.2,hp.1⟩)
    let c := fun j k => b k j
    have hc : HasBidiscCoefficients (H ∘ rev) c := by
      obtain ⟨ρ,hρ,hρ',hs⟩ := hb
      refine ⟨ρ,hρ,hρ',fun x y hx hy => ?_⟩
      apply ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 (hs y x hy hx)).congr_fun
      rintro ⟨j,k⟩
      simp [c]; ring
    have sum := global_at_slice analytic hc (fun j k => hM k j) le hz
    apply ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 sum).congr_fun
    rintro ⟨j,k⟩
    simp [c]; ring

#print axioms global_taylor_of_bounded_coeff
end Optim.BohrRadius.PositiveReal
