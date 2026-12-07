import JoinedLocalization
import JointGaugeSign
import ExactReducing
noncomputable section
set_option maxHeartbeats 2800000
namespace Bidisc.CoeffGram
open Optim.BohrRadius Optim.BohrRadius.PositiveReal Bidisc.Agler Bohr135.Sector
open scoped InnerProductSpace ComplexOrder
variable {H : Pt → ℂ} {a : Coeff} {K L : Bidisc.Agler.Kernel DiscData}
    [Fact K.PosSemidef] [Fact L.PosSemidef]

/-- The exact polar unitary selected by the degree-ten Gram certificate
produces the single signed analytic model used by the support inequalities. -/
theorem JoinedFeatures.signed_of_strong_with_reduction (J₀ : JoinedFeatures H a K L)
    (ha : HasBidiscCoefficients H a) (weight : Coeff) (strong : StrongPolar J₀) :
    ∃ (θ t : ℝ) (α β : ℂˣ), 0≤θ ∧ θ≤Real.pi/2 ∧ 0≤t ∧ t<45181/1000000000 ∧
      (t=0 → ∃ (e : RKHS.OfKernel K) (f : RKHS.OfKernel L) (he : ‖e‖=1) (hf : ‖f‖=1),
        (‖J₀.b 0 0‖:ℂ) • e=J₀.b 0 0 ∧ (‖J₀.c 0 0‖:ℂ) • f=J₀.c 0 0 ∧
        Commute (activeProj (featurePlane e f he hf)) (padUnitary J₀.U).toContinuousLinearEquiv.toContinuousLinearMap) ∧
      ‖(α:ℂ)‖=1 ∧ ‖(β:ℂ)‖=1 ∧ ∃ M : SignedModel (fun p => H (rotateInput α β p))
        (rotateCoeff α β a) (rotateSupport α β weight) θ t,
        (∀ j k, ‖M.coeff j k‖=‖a j k‖) ∧ (∀ j k, ‖M.support j k‖=‖weight j k‖) ∧
        ∀ j k, (M.support j k*M.coeff j k).re=(weight j k*a j k).re := by
  obtain ⟨e,f,he,hf,he₀,hf₀,U,hT,ht,hClose,hδ⟩ := strong
  let J := featurePlane e f he hf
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
  have hJ : ∀ z w : ℂ, ∀ x : Plane, pencil z w (J x)=J (pencil z w x) := activeMap_pencil _ _ _ _
  obtain ⟨W,hzero,hmodel⟩ := plane_model_of_given J₀.U (kernelVector K L baseNode) J v hvJ hJ
    (given_unitary_resolvent baseNode J₀.U J₀.values J₀.state_eq)
  let T := compression (padUnitary J₀.U) J
  obtain ⟨θ,α,β,hθ,hθ',hα,hβ,M,term,supp,prod⟩ := joint_gauge_sign ha weight hv hmodel U
    (CFC.abs T) ((CFC.abs T).nonneg_iff_isPositive.mp (CFC.abs_nonneg T)) (hzero.trans hT)
  refine ⟨θ,_,α,β,hθ,hθ',ht,hδ,?_,hα,hβ,M,term,supp,prod⟩
  intro hz
  exact ⟨e,f,he,hf,he₀,hf₀,(reducing_of_exact_compression (padUnitary J₀.U) J U (hClose.trans_eq hz)).2.2⟩

end Bidisc.CoeffGram
#print axioms Bidisc.CoeffGram.JoinedFeatures.signed_of_strong_with_reduction
