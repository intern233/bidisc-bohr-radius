import ObservedPolar
import NormalizedFinite
noncomputable section
set_option maxHeartbeats 2400000
open Optim.BohrRadius Optim.BohrRadius.PositiveReal Bidisc.Agler
open scoped ComplexOrder ComplexConjugate InnerProductSpace
namespace Bidisc.CoeffGram
variable {H : Pt → ℂ} {a : Coeff}

def PinnedPolar {K L : Bidisc.Agler.Kernel DiscData} [Fact K.PosSemidef] [Fact L.PosSemidef]
    (J₀ : JoinedFeatures H a K L) (δ : ℝ) : Prop :=
    let p := ‖J₀.b 0 0‖^2
    414/1000<p ∧ p<586/1000 ∧ ∃ (e : RKHS.OfKernel K) (f : RKHS.OfKernel L)
      (he : ‖e‖=1) (hf : ‖f‖=1),
      (‖J₀.b 0 0‖:ℂ) • e = J₀.b 0 0 ∧ (‖J₀.c 0 0‖:ℂ) • f = J₀.c 0 0 ∧
      let T := compression (padUnitary J₀.U) (featurePlane e f he hf)
      let t := (LinearMap.trace ℂ Plane (1-CFC.abs T).toLinearMap).re
      ∃ V : Plane ≃ₗᵢ[ℂ] Plane, T=V.toContinuousLinearEquiv.toContinuousLinearMap*CFC.abs T ∧
        0≤t ∧ ‖T-V.toContinuousLinearEquiv.toContinuousLinearMap‖≤t ∧
        t≤δ/(2*(414/1000)*(7/2000)*(1+998/1000))

/-- From the analytic normalization and Taylor germ of H to the pinned
singular trace of an actual original UZ realization. The remaining hypotheses
are precisely finite observations about a single degree-ten dual matrix and
its prescribed two shifts, boundary and scalar discrepancy. -/
theorem normalized_polar_of_finite {H : Pt → ℂ} {a : Coeff} (hH : Normalized H) (ha : HasBidiscCoefficients H a)
    (flip : Bool) (Z : Matrix (Fin 66) (Fin 66) ℂ) (u : Fin 66 → ℂ) (rad : Fin 66 → ℝ) (B δ : ℝ)
    (hrow : ∀ i, Z 0 i=conj (Z i 0))
    (hcol : ∀ i, Z i 0=if i=0 then -(B:ℂ)/2 else (rad i:ℂ)*u i/2)
    (hu : ∀ i : Fin 66, i≠0 → u i*conj (a (monomial i).1 (monomial i).2)=
      (‖a (monomial i).1 (monomial i).2‖:ℂ))
    (hgap : B-(∑ i : Fin 66, if i=0 then 0 else rad i*‖a (monomial i).1 (monomial i).2‖)=δ)
    (hd : δ<404/100000000)
    (hD : ∀ t : Bool, (shiftDual (J t) Z).PosSemidef)
    (hpred : ∀ t : Bool, (shiftDual (J t) Z-(2300:ℝ)⁻¹ • observationMatrix 0 firstModes (predictedRow flip t)).PosSemidef)
    (hproj : ∀ t : Bool, ((shiftDual (J t) Z).submatrix ((↑) : {i : Fin 66 // i≠0} → Fin 66)
      ((↑) : {i : Fin 66 // i≠0} → Fin 66) - (7/2000:ℝ) • modeSelector activeMode).PosSemidef) :
    ∃ (K L : Bidisc.Agler.Kernel DiscData) (hK : Fact K.PosSemidef) (hL : Fact L.PosSemidef),
      letI := hK
      letI := hL
      ∃ J₀ : JoinedFeatures H a K L, PinnedPolar J₀ δ := by
  obtain ⟨K,L,hK,hL,hjoin⟩ := normalized_joined hH ha
  let _ := hK
  let _ := hL
  obtain ⟨J₀⟩ := hjoin
  have ht := J₀.finite_slack Z u rad B ((coefficient_zero ha).trans hH.2.1) hrow hcol hu
  exact ⟨K,L,hK,hL,J₀,J₀.polar_of_observations flip _ _ (hD true) (hD false) hd
    (hpred true) (hpred false) (hproj true) (hproj false) (ht.trans hgap)⟩

#print axioms normalized_polar_of_finite
end Bidisc.CoeffGram
