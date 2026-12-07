import FrozenPhaseGoal
import WinnerLocalization
import FrozenRadius
import FamilyConclusion

namespace Bohr135.Sector
open Finset Bidisc.CoeffGram Bidisc.Agler BidiscBohr
open BidiscBohr.Certificate BidiscBohr.Certificate.Frozen Bohr135.Bootstrap
open Optim.BohrRadius Optim.BohrRadius.PositiveReal
open scoped ComplexOrder ComplexConjugate MatrixOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000

private theorem origin_observation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : Fin 66 → E) (D : M66) (q : ℝ)
    (hD : (D-q • Matrix.single 0 0 (1:ℂ)).PosSemidef) :
    2*q*‖v 0‖^2 ≤ (D*(featureMatrix v+featureMatrix v)).trace.re := by
  have tr := (Complex.nonneg_iff.mp (trace_pairing_nonneg hD (Matrix.posSemidef_gram ℂ v).transpose)).1
  have h : ((Matrix.single 0 0 (1:ℂ) * featureMatrix v).trace).re = ‖v 0‖^2 := by
    simp only [Matrix.trace_single_mul,one_smul,featureMatrix,Matrix.transpose_apply,Matrix.gram_apply]
    exact inner_self_eq_norm_sq (𝕜:=ℂ) (v 0)
  rw [sub_mul,Matrix.trace_sub,Complex.sub_re,smul_mul_assoc,Matrix.trace_smul,Complex.smul_re,smul_eq_mul,h] at tr
  rw [Matrix.mul_add,Matrix.trace_add,Complex.add_re]
  linarith only [tr]

private theorem positive_radius_series {H : Pt → ℂ} {a : Coeff}
    (hH : Normalized H) (ha : HasBidiscCoefficients H a) :
    Summable (fun n => (radiusQ:ℝ)^n*actualMass a n) := by
  have hr : 0≤(radiusQ:ℝ) := by norm_num [radiusQ]
  apply (linear_tail (fun n => mul_nonneg (pow_nonneg hr n) (actualMass_nonneg a n)) _).1
  intro n hn
  have hp : 1≤(n:ℝ) := by exact_mod_cast (by omega : 1≤n)
  have hs : Real.sqrt n≤n := (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
  have h := mul_le_mul_of_nonneg_left ((actualMass_le hH ha n).trans (mul_le_mul_of_nonneg_left hs (by norm_num)))
    (pow_nonneg hr n)
  linarith only [h]

theorem model_winner_of_rectangle {H : Pt → ℂ} {a : Coeff}
    (hH : Normalized H) (ha : HasBidiscCoefficients H a) {r : ℝ} (hr : 0≤r)
    (hR : r≤(radiusQ:ℝ)) (N : ℕ) (hw : 1<finiteMajorant (withoutConstant a) r N) :
    1≤∑' n,(radiusQ:ℝ)^n*actualMass a n :=
  (hw.le.trans (finiteMajorant_mono hr hR)).trans
    (finite_rectangle_le _ (by norm_num [radiusQ]) (positive_radius_series hH ha) _)

private theorem phase_norm_one (z : ℂ) : supportPhase (‖z‖:ℂ)=1 := by
  by_cases hz : z=0
  · simp [hz,supportPhase]
  · have hn := norm_ne_zero_iff.mpr hz
    simp [supportPhase,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z),hn]

private theorem positive_shift_of_prediction (D : M66) (flip b : Bool)
    (h : (D-(2300:ℝ)⁻¹ • observationMatrix 0 firstModes (predictedRow flip b)).PosSemidef) :
    D.PosSemidef := by
  have obs : (observationMatrix 0 firstModes (predictedRow flip b)).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ (fun i _ => Matrix.posSemidef_vecMulVec_self_star _)
  have all := h.add (obs.smul (by norm_num : (0:ℝ)≤(2300:ℝ)⁻¹))
  rwa [sub_add_cancel] at all

/-- The frozen phase tests apply to every germ whose complete norm sum at R₀ reaches one. -/
theorem oriented_winner_of_phase_alternative
    (hphase : ∀ u : Fin 66 → ℂ, (∀ i, ‖u i‖=1) → u 1=1 → u 2=1 → FrozenPhaseAlternative u)
    {H : Pt → ℂ} {a : Coeff} (hH : Normalized H) (ha : HasBidiscCoefficients H a)
    (hwin : 1≤∑' n,(radiusQ:ℝ)^n*actualMass a n) :
    ∃ (G : Pt → ℂ) (b : Coeff), Normalized G ∧ HasBidiscCoefficients G b ∧ (∀ j k, ‖b j k‖=‖a j k‖) ∧
      (∃ u v : ℂ, ‖u‖=1 ∧ ‖v‖=1 ∧ (∀ p, G p=H (u*p.1,v*p.2)) ∧ (∀ j k, b j k=a j k*u^j*v^k)) ∧
      ∃ (K L : Kernel DiscData) (hK : Fact K.PosSemidef) (hL : Fact L.PosSemidef),
        letI := hK
        letI := hL
        ∃ J₀ : JoinedFeatures G b K L, StrongPolar J₀ := by
  obtain ⟨u₀,v₀,G,b,hu₀,hv₀,hG₀,hb₀,hG,hb,hba,h10,h01⟩ := normalize_first hH ha
  let u (i : Fin 66) := supportPhase (b (monomial i).1 (monomial i).2)
  have huv (i) : ‖u i‖=1 := (supportPhase_properties _).1
  have u1 : u 1=1 := by change supportPhase (b 1 0)=1; rw [h10]; exact phase_norm_one _
  have u2 : u 2=1 := by change supportPhase (b 0 1)=1; rw [h01]; exact phase_norm_one _
  have hm (n : ℕ) : actualMass b n=actualMass a n := by simp only [actualMass,hba]
  have hw' : 1≤∑' n,(radiusQ:ℝ)^n*actualMass b n := by simpa only [hm] using hwin
  have hgap : packetB-(∑ i : Fin 66, if i=0 then 0 else packetRad i*‖b (monomial i).1 (monomial i).2‖)=trueSlack b := by
    rw [raw_sum_eq]; norm_num [packetB,certificateQ,trueSlack]
  have rz := phaseDual_row (dyadic base) modeUnweighted u packetRad packetB
  have cz := phaseDual_col (dyadic base) modeUnweighted u packetRad packetB u1 u2
  have ph (i : Fin 66) (_ : i≠0) : u i*conj (b (monomial i).1 (monomial i).2)=(‖b (monomial i).1 (monomial i).2‖:ℂ) :=
    (supportPhase_properties _).2
  refine ⟨G,b,hG,hb,hba,⟨u₀,v₀,hu₀,hv₀,hG₀,hb₀⟩,?_⟩
  rcases hphase u huv u1 u2 with hex|⟨flip,hpred,hproj⟩
  · exfalso
    obtain ⟨K,L,hK,hL,hjoin⟩ := normalized_joined hG hb
    let _ := hK
    let _ := hL
    obtain ⟨J₀⟩ := hjoin
    have ht := (J₀.finite_slack (frozenDual u) u packetRad packetB ((coefficient_zero hb).trans hG.2.1) rz cz ph).trans hgap
    have e := origin_observation (finiteFeature J₀.b) _ _ (hex true)
    have f := origin_observation (finiteFeature J₀.c) _ _ (hex false)
    change 2*(2021/1000000000:ℝ)*‖J₀.b 0 0‖^2 ≤ _ at e
    change 2*(2021/1000000000:ℝ)*‖J₀.c 0 0‖^2 ≤ _ at f
    have hs : trueSlack b<404/100000000 := winning_slack (actualMass_nonneg _) (actualMass_le hG hb) hw'
    change (frozenShift u true*_).trace.re+(frozenShift u false*_).trace.re=_ at ht
    linarith only [J₀.base_masses,e,f,hs,ht]
  · exact winner_polar_of_finite hG hb flip (frozenDual u) u packetRad packetB rz cz ph hgap hw'
      (fun b => positive_shift_of_prediction _ _ _ (hpred b)) hpred hproj

/-- The frozen phase tests apply to every germ whose complete norm sum at R₀ reaches one. -/
theorem oriented_winner_of_frozen_phases
    (hr : ∀ b, (originalResidual b).PosSemidef) (hc : ∀ b k, (originalCube b k).PosSemidef)
    (hphase : ∀ u : Fin 66 → ℂ, (∀ i, ‖u i‖=1) → u 1=1 → u 2=1 → FrozenPhaseAlternative u)
    {H : Pt → ℂ} {a : Coeff} (hH : Normalized H) (ha : HasBidiscCoefficients H a)
    (hwin : 1≤∑' n,(radiusQ:ℝ)^n*actualMass a n) :
    ∃ (G : Pt → ℂ) (b : Coeff), Normalized G ∧ HasBidiscCoefficients G b ∧ (∀ j k, ‖b j k‖=‖a j k‖) ∧
      (∃ u v : ℂ, ‖u‖=1 ∧ ‖v‖=1 ∧ (∀ p, G p=H (u*p.1,v*p.2)) ∧ (∀ j k, b j k=a j k*u^j*v^k)) ∧
      ∃ (K L : Kernel DiscData) (hK : Fact K.PosSemidef) (hL : Fact L.PosSemidef),
        letI := hK
        letI := hL
        ∃ J₀ : JoinedFeatures G b K L, StrongPolar J₀ := by
  exact oriented_winner_of_phase_alternative hphase hH ha hwin

/-- The frozen phase tests apply to every germ whose complete norm sum at R₀ reaches one. -/
theorem winner_of_frozen_phases
    (hr : ∀ b, (originalResidual b).PosSemidef) (hc : ∀ b k, (originalCube b k).PosSemidef)
    (hphase : ∀ u : Fin 66 → ℂ, (∀ i, ‖u i‖=1) → u 1=1 → u 2=1 → FrozenPhaseAlternative u)
    {H : Pt → ℂ} {a : Coeff} (hH : Normalized H) (ha : HasBidiscCoefficients H a)
    (hwin : 1≤∑' n,(radiusQ:ℝ)^n*actualMass a n) :
    ∃ (G : Pt → ℂ) (b : Coeff), Normalized G ∧ HasBidiscCoefficients G b ∧ (∀ j k, ‖b j k‖=‖a j k‖) ∧
      ∃ (K L : Kernel DiscData) (hK : Fact K.PosSemidef) (hL : Fact L.PosSemidef),
        letI := hK
        letI := hL
        ∃ J₀ : JoinedFeatures G b K L, StrongPolar J₀ := by
  obtain ⟨G,b,hG,hb,hnorm,_,hJ⟩ := oriented_winner_of_frozen_phases hr hc hphase hH ha hwin
  exact ⟨G,b,hG,hb,hnorm,hJ⟩

/-- A genuine counterexample at the candidate radius would give an actual normalized
holomorphic germ with the same coefficient moduli and a strongly pinned polar realization. -/
theorem model_counterexample_polar
    (hr : ∀ b, (originalResidual b).PosSemidef) (hc : ∀ b k, (originalCube b k).PosSemidef)
    (hphase : ∀ u : Fin 66 → ℂ, (∀ i, ‖u i‖=1) → u 1=1 → u 2=1 → FrozenPhaseAlternative u)
    {H : Pt → ℂ} {a : Coeff} (hH : Normalized H) (ha : HasBidiscCoefficients H a)
    {N : ℕ} (hw : 1 < finiteMajorant (withoutConstant a) Original.modelRadius N) :
    ∃ (G : Pt → ℂ) (b : Coeff), Normalized G ∧ HasBidiscCoefficients G b ∧ (∀ j k, ‖b j k‖=‖a j k‖) ∧
      ∃ (K L : Kernel DiscData) (hK : Fact K.PosSemidef) (hL : Fact L.PosSemidef),
        letI := hK
        letI := hL
        ∃ J₀ : JoinedFeatures G b K L, StrongPolar J₀ := by
  have hwin := model_winner_of_rectangle hH ha Original.modelRadius_spec.1.1.le
    (Original.modelRadius_lt_hi.le.trans (by norm_num [Original.hi,Original.lowerNumerator,radiusQ])) N hw
  exact winner_of_frozen_phases hr hc hphase hH ha hwin

#print axioms origin_observation
#print axioms model_counterexample_polar
end
end Bohr135.Sector
