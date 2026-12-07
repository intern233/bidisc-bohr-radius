import ADReindex
open Matrix MeasureTheory Filter Set Optim.BohrRadius
open scoped Matrix.Norms.L2Operator ComplexOrder ComplexConjugate Topology
namespace Bohr135.Axis.Difference
open BidiscBohr Support SupportLayers SC Raw.Difference
noncomputable section

theorem ph_polar (θ ρ : ℝ) : ph θ ρ=polarPhase ρ (Real.cos θ) (Real.sin θ) 0 0 := by
  funext j k
  simp only [ph,polarPhase,phaseDirection,polarModelCoeff_eq_original,map_div₀,Complex.conj_ofReal,mul_div_assoc]
theorem ph_ref (ρ : ℝ) : ph referenceAngle ρ=rawPhase ρ := rfl

private theorem lipschitz_one {F : ℂ × ℂ → M₂} {a : Fin 2 → Fin 2 → ℕ → ℕ → ℂ}
    (hF : ∀ i j, AnalyticOn ℂ (fun p => F p i j) unitBidisc)
    (ha : ∀ i j, HasBidiscCoefficients (fun p => F p i j) (a i j))
    (hc : (F (0,0)).IsHermitian) (hp : ∀ p∈unitBidisc, (F p+(F p).conjTranspose).PosSemidef)
    (p : Ind) (E E' : M₂) :
    |momentValue a 1 p E-momentValue a 1 p E'| ≤ (mult p.1 p.2:ℝ)*frob (E-E')*(2*(F (0,0)).trace.re) := by
  have hc' : Continuous (fun σ => |momentValue a σ p E-momentValue a σ p E'|) := by unfold momentValue; fun_prop
  apply le_of_tendsto ((hc'.tendsto' (1:ℝ) _ rfl).mono_left (nhdsWithin_le_nhds (s:=Set.Iio 1)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))] with σ hσ hσ'
  exact AngleDifference.moment_lipschitz hF ha hc hp _ _ _ hσ'.le hσ

private theorem bound_list {ι : Type} (l : List ι) (u v d : ι → ℝ) {t : ℝ}
    (h : ∀ i, |u i-v i|≤d i*t) : |(l.map u).sum-(l.map v).sum| ≤ (l.map d).sum*t := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.sum_cons,List.map_cons,add_mul]
    rw [show u p+(l.map u).sum-(v p+(l.map v).sum)=(u p-v p)+((l.map u).sum-(l.map v).sum) by ring]
    exact (abs_add_le _ _).trans (add_le_add (h p) ih)

theorem actual_D {F : ℂ × ℂ → M₂} (hF : AnalyticOn ℂ F unitBidisc)
    (hp : ∀ p∈unitBidisc, (F p+(F p).conjTranspose).PosSemidef)
    (hc : (F (0,0)).PosSemidef) (θ ρ : ℝ) {b b' : ℕ → ℕ → ℂ}
    (hb : HasBidiscCoefficients (bidiscProduct (angleU θ) referenceState F) b)
    (hb' : HasBidiscCoefficients (bidiscProduct referenceU referenceState F) b') :
    |truncSupport b (polarPhase ρ (Real.cos θ) (Real.sin θ) 0 0) 10 -
      truncSupport b' (rawPhase ρ) 10| ≤ (2*(F (0,0)).trace.re)*discrepancy θ referenceAngle ρ := by
  obtain ⟨a,he,ha⟩ := matrix_entry_germs hF
  have hu : allConvolution a (angleProduct θ)=b :=
    Bidisc.CoeffGram.coefficients_unique (actual_convolution _ _ (angle_outer_coefficients θ) ha) hb
  have hv : allConvolution a (angleProduct referenceAngle)=b' :=
    Bidisc.CoeffGram.coefficients_unique (actual_convolution _ _ canonical_outer_coefficients ha) hb'
  rw [←ph_polar,←ph_ref,←hu,←hv,←ten_moment_reindex,←ten_moment_reindex,mul_comm]
  apply bound_list
  intro p
  exact lipschitz_one he ha hc.isHermitian hp p (termMatrix θ ρ p) (termMatrix referenceAngle ρ p)

#print axioms actual_D
end
end Bohr135.Axis.Difference
