import UniversalPolarLayers
import SectorCertified
import NormalizedPolar

noncomputable section
namespace Bohr135.Sector
open Bidisc.CoeffGram Bidisc.Agler Optim.BohrRadius Optim.BohrRadius.PositiveReal
open Bohr135.Bootstrap Bohr135.Polar Finset
open scoped InnerProductSpace

def actualMass (a : ℕ → ℕ → ℂ) (n : ℕ) : ℝ :=
  if n=0 then 0 else ∑ j : Fin (n+1), ‖a j (n-j)‖

theorem actualMass_nonneg (a : ℕ → ℕ → ℂ) (n : ℕ) : 0≤actualMass a n := by
  unfold actualMass
  split_ifs
  · exact le_refl _
  · exact sum_nonneg fun _ _ => norm_nonneg _

theorem actualMass_le {H : Pt → ℂ} {a : Coeff} (hH : Normalized H)
    (ha : HasBidiscCoefficients H a) (n : ℕ) : actualMass a n≤2*Real.sqrt n := by
  by_cases hn : n=0
  · simp [actualMass,hn]
  have h := newman_layer hH ha (by omega : 1≤n)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [actualMass,if_neg hn,Fin.sum_univ_eq_sum_range (fun j => ‖a j (n-j)‖)]
  exact h

def trueSlack (a : Coeff) : ℝ :=
  (certificateQ:ℝ)-∑ n ∈ range 11, (baseRadiusQ:ℝ)^n*actualMass a n

def StrongPolar {H : Pt → ℂ} {a : Coeff} {K L : Kernel DiscData}
    [Fact K.PosSemidef] [Fact L.PosSemidef] (J₀ : JoinedFeatures H a K L) : Prop :=
  ∃ (e : RKHS.OfKernel K) (f : RKHS.OfKernel L) (he : ‖e‖=1) (hf : ‖f‖=1),
    (‖J₀.b 0 0‖:ℂ) • e=J₀.b 0 0 ∧ (‖J₀.c 0 0‖:ℂ) • f=J₀.c 0 0 ∧
    let T := compression (padUnitary J₀.U) (featurePlane e f he hf)
    let t := (LinearMap.trace ℂ Plane (1-CFC.abs T).toLinearMap).re
    ∃ V : Plane ≃ₗᵢ[ℂ] Plane, T=V.toContinuousLinearEquiv.toContinuousLinearMap*CFC.abs T ∧
      0≤t ∧ ‖T-V.toContinuousLinearEquiv.toContinuousLinearMap‖≤t ∧ t<45181/1000000000

/-- Any actual joint Herglotz/Gram witness passing the degree-ten polar
observations has the sharp page-seven trace bound. There is no remaining
hypothesis on its unitary, its angle, or any infinite coefficient comparison. -/
theorem joined_localize {H : Pt → ℂ} {a : Coeff} (hH : Normalized H)
    (ha : HasBidiscCoefficients H a) {K L : Kernel DiscData}
    [Fact K.PosSemidef] [Fact L.PosSemidef]
    (J₀ : JoinedFeatures H a K L) (hpin : PinnedPolar J₀ (trueSlack a))
    (hwin : 1≤∑' n, (radiusQ:ℝ)^n*actualMass a n) : StrongPolar J₀ := by
  obtain ⟨_,_,e,f,he,hf,he₀,hf₀,V,hT,ht,hV,hδ⟩ := hpin
  let J := featurePlane e f he hf
  let W := padUnitary J₀.U
  let v : Plane := WithLp.toLp 2 ((‖J₀.b 0 0‖:ℂ),(‖J₀.c 0 0‖:ℂ))
  have hv : ‖v‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simpa [v,Complex.norm_real,Real.norm_of_nonneg] using J₀.base_masses
  have hvJ : J v=pad (kernelVector K L baseNode) := by
    have hb := J₀.first_jet.1.trans (J₀.feature_eq baseNode).1
    have hc := J₀.first_jet.2.1.trans (J₀.feature_eq baseNode).2
    change WithLp.toLp 2 ((‖J₀.b 0 0‖:ℂ) • (halfEmbed _ e),(‖J₀.c 0 0‖:ℂ) • (halfEmbed _ f))=_
    rw [← map_smul,← map_smul,he₀,hf₀,hb,hc]
    rfl
  have hJ : ∀ z w : ℂ, ∀ x : Plane, pencil z w (J x)=J (pencil z w x) :=
    activeMap_pencil _ _ _ _
  obtain ⟨θ,hθ,hl⟩ := universal_polar_layers W J hJ V ht hV v hv a (by
    intro ζ hζ n hn
    rw [hvJ]
    exact joined_taylor_moment hH ha J₀ ζ hζ.le n hn)
  refine ⟨e,f,he,hf,he₀,hf₀,V,hT,ht,hV,bootstrap_leakage θ hθ ht
    (actualMass_nonneg a) (actualMass_le hH ha) hwin hδ ?_⟩
  intro n
  by_cases hz : n=0
  · simp [hz,actualMass,weightQ,familyLayer,momentTerm]
  · simpa only [actualMass,if_neg hz] using hl n

#print axioms joined_localize
end Bohr135.Sector
