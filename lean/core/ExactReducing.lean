import ActiveCorner
import Mathlib.Analysis.Complex.AbsMax
noncomputable section
namespace Bidisc.Agler
open ContinuousLinearMap Optim.BohrRadius
open scoped InnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- At zero compression loss the very same geometric active plane reduces
the original state unitary, including in infinite multiplicity. -/
theorem reducing_of_exact_compression (W : SumSpace E F ≃ₗᵢ[ℂ] SumSpace E F)
    (J : Plane →ₗᵢ[ℂ] SumSpace E F) (U : Plane ≃ₗᵢ[ℂ] Plane)
    (hT : ‖compression W J-U.toContinuousLinearEquiv.toContinuousLinearMap‖≤0) :
    (∀ x : Plane, W (J x)=J (U x)) ∧
    (∀ x : Plane, W.symm (J x)=J (U.symm x)) ∧
    Commute (activeProj J) W.toContinuousLinearEquiv.toContinuousLinearMap := by
  have exactT := sub_eq_zero.mp (norm_le_zero_iff.mp hT)
  have T (x : Plane) : J.toContinuousLinearMap.adjoint (W (J x))=U x :=
    DFunLike.congr_fun exactT x
  have e (x : Plane) : W (J x)=J (U x) := by
    have sq := active_energy J (W (J x))
    rw [T,U.norm_map,W.norm_map,J.norm_map] at sq
    have eq : ‖W (J x)-activeProj J (W (J x))‖=0 := by nlinarith [norm_nonneg (W (J x)-activeProj J (W (J x)))]
    have h := sub_eq_zero.mp (norm_eq_zero.mp eq)
    change W (J x)=J (J.toContinuousLinearMap.adjoint (W (J x))) at h
    rwa [T] at h
  have d (x : Plane) : W.symm (J x)=J (U.symm x) := by
    apply W.injective
    rw [W.apply_symm_apply,e,U.apply_symm_apply]
  have id : W.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp J.toContinuousLinearMap =
      J.toContinuousLinearMap.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap := ContinuousLinearMap.ext d
  have ad := congrArg adjoint id
  simp only [adjoint_comp,W.symm.adjoint_eq_symm,U.symm.adjoint_eq_symm,LinearIsometryEquiv.symm_symm] at ad
  refine ⟨e,d,?_⟩
  ext1 x
  change J (J.toContinuousLinearMap.adjoint (W x)) = W (J (J.toContinuousLinearMap.adjoint x))
  rw [e]
  exact congrArg J (DFunLike.congr_fun ad x)

/-- A holomorphic contractive transfer that is isometric at zero is
constant throughout the bidisc, by the vector maximum-modulus principle. -/
theorem transfer_constant_of_isometry (W : ℂ × ℂ → (Plane →L[ℂ] Plane))
    (hh : ∀ p : DiscData, AnalyticAt ℂ W p.val ∧ ‖W p.val‖≤1)
    (iso : ∀ x : Plane, ‖W 0 x‖=‖x‖) (p : DiscData) : W p.val=W 0 := by
  have dom : unitBidisc = Metric.ball (0:ℂ × ℂ) 1 := by
    ext q
    simp [unitBidisc,Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
  have op : IsOpen unitBidisc := dom ▸ Metric.isOpen_ball
  have cn : IsPreconnected unitBidisc := dom ▸ (convex_ball (0:ℂ × ℂ) (1:ℝ)).isPreconnected
  have z : (0:ℂ × ℂ)∈unitBidisc := by simp [unitBidisc]
  ext1 x
  let f (q : ℂ × ℂ) := W q x
  have diff : DifferentiableOn ℂ f unitBidisc := by
    intro q hq
    exact (((ContinuousLinearMap.apply ℂ Plane x).analyticAt _).comp (f:=W) (hh ⟨q,hq⟩).1).differentiableAt.differentiableWithinAt
  have mx : IsMaxOn (norm ∘ f) unitBidisc 0 := by
    intro q hq
    change ‖W q x‖≤‖W 0 x‖
    rw [iso]
    exact ((W q).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (hh ⟨q,hq⟩).2)
  exact Complex.eqOn_of_isPreconnected_of_isMaxOn_norm cn op diff z mx p.property

end Bidisc.Agler
#print axioms Bidisc.Agler.reducing_of_exact_compression
#print axioms Bidisc.Agler.transfer_constant_of_isometry
