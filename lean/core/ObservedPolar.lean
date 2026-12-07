import ObservedCompression
import PolarAbsolute
noncomputable section
set_option maxHeartbeats 2400000
open Optim.BohrRadius Bidisc.Agler
open scoped ComplexOrder InnerProductSpace
namespace Bidisc.CoeffGram
variable {H : Pt → ℂ} {a : Coeff} {K L : Bidisc.Agler.Kernel DiscData}
  [Fact K.PosSemidef] [Fact L.PosSemidef]

/-- The exact positive polar factor and quantitative trace defect of the
same compression that comes from the genuine normalized H's actual
degree-ten Gram matrices and unitary state. -/
theorem JoinedFeatures.polar_of_observations (J₀ : JoinedFeatures H a K L) (flip : Bool)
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
      let t := (LinearMap.trace ℂ Plane (1-CFC.abs T).toLinearMap).re
      ∃ V : Plane ≃ₗᵢ[ℂ] Plane, T=V.toContinuousLinearEquiv.toContinuousLinearMap*CFC.abs T ∧
        0≤t ∧ ‖T-V.toContinuousLinearEquiv.toContinuousLinearMap‖≤t ∧
        t≤δ/(2*(414/1000)*(7/2000)*(1+998/1000)) := by
  obtain ⟨hp,hq,e,f,he,hf,he',hf',hres⟩ :=
    J₀.compression_of_observations flip D₁ D₂ hD₁ hD₂ hd ha₁ ha₂ hb₁ hb₂ hδ
  exact ⟨hp,hq,e,f,he,hf,he',hf',Bohr135.Bootstrap.trace_defect_compression _
    (compression_contractive (padUnitary J₀.U) (featurePlane e f he hf)) plane_finrank planeBasis hd hp.le hq.le hres⟩

#print axioms JoinedFeatures.polar_of_observations
end Bidisc.CoeffGram
