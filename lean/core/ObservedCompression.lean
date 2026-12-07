import ObservationMass
import CompressionDefect
import PlaneAxes
noncomputable section
set_option maxHeartbeats 2400000
open Optim.BohrRadius Bidisc.Agler
open scoped ComplexOrder InnerProductSpace
namespace Bidisc.CoeffGram

def activeMode (j : Fin 2) : {i : Fin 66 // i≠0} :=
  ⟨firstModes j,by fin_cases j <;> decide⟩

private theorem self_direction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) (hx : x≠0) : ∃ e : E, ‖e‖=1 ∧ (‖x‖:ℂ) • e = x := by
  have hn : ‖x‖≠0 := norm_ne_zero_iff.mpr hx
  have hc : (‖x‖:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hn
  refine ⟨(‖x‖:ℂ)⁻¹ • x,?_,?_⟩
  · simp [norm_smul,Complex.norm_real,Real.norm_of_nonneg,hn]
  · rw [smul_smul,mul_inv_cancel₀ hc,one_smul]

variable {H : Pt → ℂ} {a : Coeff} {K L : Bidisc.Agler.Kernel DiscData}
  [Fact K.PosSemidef] [Fact L.PosSemidef]

/-- From the finite degree-ten trace slack and the two concrete page-six
matrix inequalities, obtain the inputs to the genuine two-dimensional
trace-defect bound for the compression of this same original realization. -/
theorem JoinedFeatures.compression_of_observations (J₀ : JoinedFeatures H a K L) (flip : Bool)
    (D₁ D₂ : Matrix (Fin 66) (Fin 66) ℂ) (hD₁ : D₁.PosSemidef) (hD₂ : D₂.PosSemidef)
    {δ : ℝ} (hd : δ<404/100000000)
    (ha₁ : (D₁-(2300:ℝ)⁻¹ • observationMatrix 0 firstModes (predictedRow flip true)).PosSemidef)
    (ha₂ : (D₂-(2300:ℝ)⁻¹ • observationMatrix 0 firstModes (predictedRow flip false)).PosSemidef)
    (hb₁ : (D₁.submatrix ((↑) : {i : Fin 66 // i≠0} → Fin 66) ((↑) : {i : Fin 66 // i≠0} → Fin 66) -
      (7/2000:ℝ) • modeSelector activeMode).PosSemidef)
    (hb₂ : (D₂.submatrix ((↑) : {i : Fin 66 // i≠0} → Fin 66) ((↑) : {i : Fin 66 // i≠0} → Fin 66) -
      (7/2000:ℝ) • modeSelector activeMode).PosSemidef)
    (hδ : (D₁*(featureMatrix (finiteFeature J₀.b)+featureMatrix (finiteFeature J₀.b))).trace.re+
      (D₂*(featureMatrix (finiteFeature J₀.c)+featureMatrix (finiteFeature J₀.c))).trace.re=δ) :
    let p := ‖J₀.b 0 0‖^2
    414/1000<p ∧ p<586/1000 ∧ ∃ (e : RKHS.OfKernel K) (f : RKHS.OfKernel L)
      (he : ‖e‖=1) (hf : ‖f‖=1),
      (‖J₀.b 0 0‖:ℂ) • e = J₀.b 0 0 ∧ (‖J₀.c 0 0‖:ℂ) • f = J₀.c 0 0 ∧
      let T := compression (padUnitary J₀.U) (featurePlane e f he hf)
      2*(7/2000:ℝ)*(p*(1-‖T (planeBasis 0)‖^2)+(1-p)*(1-‖T (planeBasis 1)‖^2))≤δ := by
  obtain ⟨hp,hq⟩ := J₀.pinned_of_certificate flip D₁ D₂ hd ha₁ ha₂ hδ
  have hb : J₀.b 0 0≠0 := by intro h; rw [h] at hp; norm_num at hp
  have hc : J₀.c 0 0≠0 := by
    intro h
    have hm := J₀.base_masses
    rw [h] at hm
    simp only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero] at hm
    linarith only [hq,hm]
  obtain ⟨e,he,he'⟩ := self_direction (J₀.b 0 0) hb
  obtain ⟨f,hf,hf'⟩ := self_direction (J₀.c 0 0) hc
  have u : finiteFeature J₀.b 0 ∈ (ℂ ∙ e) := by
    change J₀.b 0 0 ∈ _
    rw [← he']; exact (ℂ ∙ e).smul_mem _ (Submodule.mem_span_singleton_self e)
  have v : finiteFeature J₀.c 0 ∈ (ℂ ∙ f) := by
    change J₀.c 0 0 ∈ _
    rw [← hf']; exact (ℂ ∙ f).smul_mem _ (Submodule.mem_span_singleton_self f)
  have residual := two_projected_residuals D₁ D₂ hD₁ hD₂ 0 activeMode (finiteFeature J₀.b) (finiteFeature J₀.c)
    (ℂ ∙ e) (ℂ ∙ f) u v hb₁ hb₂ hδ
  simp only [Fin.sum_univ_two] at residual
  let R₁ (j k : ℕ) := ‖J₀.b j k-(ℂ ∙ e).starProjection (J₀.b j k)‖^2
  let R₂ (j k : ℕ) := ‖J₀.c j k-(ℂ ∙ f).starProjection (J₀.c j k)‖^2
  change 2*(7/2000:ℝ)*((R₁ 1 0+R₁ 0 1)+(R₂ 1 0+R₂ 0 1))≤δ at residual
  have hx := J₀.weighted_defects e f he hf _ _ he' hf'
  let T := compression (padUnitary J₀.U) (featurePlane e f he hf)
  have hw₁ : R₁ 1 0+R₂ 1 0=‖J₀.b 0 0‖^2*(1-‖T (planeBasis 0)‖^2) := by
    simpa only [R₁,R₂,planeBasis_zero,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)] using hx.1
  have hw₂ : R₁ 0 1+R₂ 0 1=‖J₀.c 0 0‖^2*(1-‖T (planeBasis 1)‖^2) := by
    simpa only [R₁,R₂,planeBasis_one,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)] using hx.2
  have hc' : 1-‖J₀.b 0 0‖^2=‖J₀.c 0 0‖^2 := by linarith only [J₀.base_masses]
  refine ⟨hp,hq,e,f,he,hf,he',hf',?_⟩
  change 2*(7/2000:ℝ)*(‖J₀.b 0 0‖^2*(1-‖T (planeBasis 0)‖^2)+(1-‖J₀.b 0 0‖^2)*(1-‖T (planeBasis 1)‖^2))≤δ
  rw [hc',← hw₁,← hw₂]
  linarith only [residual]

#print axioms JoinedFeatures.compression_of_observations
end Bidisc.CoeffGram
