import PlaneTranspose
import HerglotzPlane
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.StarOrder

noncomputable section
namespace Bidisc.Agler
open ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ComplexOrder
abbrev PlaneEnd := Plane →L[ℂ] Plane

theorem planeTranspose_one : planeTranspose (1:PlaneEnd)=1 := by
  have e := planeTranspose_pencil 1 1
  have h : pencil (E:=ℂ) (F:=ℂ) 1 1=(1:PlaneEnd) := by
    ext1 x
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext (one_mul _) (one_mul _)
  simpa only [h] using e

theorem planeTranspose_sub (A B : PlaneEnd) : planeTranspose (A-B)=planeTranspose A-planeTranspose B :=
  planeTransposeL.map_sub A B

theorem planeTranspose_star (A : PlaneEnd) : planeTranspose (star A)=star (planeTranspose A) := by
  apply transpose_ext
  intro x y
  rw [planeTranspose_moment]
  change ⟪y,A.adjoint x⟫_ℂ = ⟪conjugatePlane x,(planeTranspose A).adjoint (conjugatePlane y)⟫_ℂ
  rw [adjoint_inner_right,adjoint_inner_right]
  simpa only [inner_conj_symm] using (congrArg conj (planeTranspose_moment A y x)).symm

theorem planeTranspose_positive (A : PlaneEnd) (ha : A.IsPositive) : (planeTranspose A).IsPositive := by
  rw [isPositive_iff_complex] at ha ⊢
  intro x
  have h := congrArg conj (planeTranspose_moment A (conjugatePlane x) (conjugatePlane x))
  simp only [conjugatePlane_twice,inner_conj_symm] at h
  rw [h]
  exact ha _

theorem planeTranspose_trace (A : PlaneEnd) :
    LinearMap.trace ℂ Plane (planeTranspose A).toLinearMap=LinearMap.trace ℂ Plane A.toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner _ planeBasis,LinearMap.trace_eq_sum_inner _ planeBasis]
  apply Finset.sum_congr rfl
  intro i _
  have basis_conj : conjugatePlane (planeBasis i)=planeBasis i := by
    fin_cases i
    · change conjugatePlane (planeBasis 0)=planeBasis 0
      rw [planeBasis_zero]; apply (WithLp.equiv 2 _).injective
      exact Prod.ext (map_one _) (map_zero _)
    · change conjugatePlane (planeBasis 1)=planeBasis 1
      rw [planeBasis_one]; apply (WithLp.equiv 2 _).injective
      exact Prod.ext (map_zero _) (map_one _)
  change ⟪planeBasis i,planeTranspose A (planeBasis i)⟫_ℂ=⟪planeBasis i,A (planeBasis i)⟫_ℂ
  simpa only [basis_conj] using planeTranspose_moment A (planeBasis i) (planeBasis i)

def transposeUnit (u : PlaneEndˣ) : PlaneEndˣ where
  val := planeTranspose (u:PlaneEnd)
  inv := planeTranspose (↑u⁻¹:PlaneEnd)
  val_inv := by rw [← planeTranspose_mul,Units.inv_mul,planeTranspose_one]
  inv_val := by rw [← planeTranspose_mul,Units.mul_inv,planeTranspose_one]

def operatorUnit (u : Plane ≃ₗᵢ[ℂ] Plane) : PlaneEndˣ where
  val := u.toContinuousLinearEquiv.toContinuousLinearMap
  inv := u.symm.toContinuousLinearEquiv.toContinuousLinearMap
  val_inv := ContinuousLinearMap.ext (fun x => u.apply_symm_apply x)
  inv_val := ContinuousLinearMap.ext (fun x => u.symm_apply_apply x)

theorem transpose_polar (T P : PlaneEnd) (U : Plane ≃ₗᵢ[ℂ] Plane)
    (hT : T=U.toContinuousLinearEquiv.toContinuousLinearMap*P) (hp : P.IsPositive) :
    let Q := transposeUnit (operatorUnit U)
    planeTranspose T=planeTranspose P*(Q:PlaneEnd) ∧ (planeTranspose P).IsPositive ∧
    (LinearMap.trace ℂ Plane (1-planeTranspose P).toLinearMap).re =
      (LinearMap.trace ℂ Plane (1-P).toLinearMap).re ∧
    ‖(Q:PlaneEnd)‖≤1 ∧ ‖(↑Q⁻¹:PlaneEnd)‖≤1 ∧ star (Q:PlaneEnd)=(↑Q⁻¹:PlaneEnd) := by
  dsimp only
  refine ⟨by rw [hT,planeTranspose_mul];rfl,planeTranspose_positive P hp,?_,?_,?_,?_⟩
  · rw [← planeTranspose_one,← planeTranspose_sub,planeTranspose_trace,planeTranspose_one]
  · change ‖planeTranspose U.toContinuousLinearEquiv.toContinuousLinearMap‖≤1
    rw [planeTranspose_norm]
    exact U.toContinuousLinearEquiv.toContinuousLinearMap.opNorm_le_bound zero_le_one (by intro x;simp)
  · change ‖planeTranspose U.symm.toContinuousLinearEquiv.toContinuousLinearMap‖≤1
    rw [planeTranspose_norm]
    exact U.symm.toContinuousLinearEquiv.toContinuousLinearMap.opNorm_le_bound zero_le_one (by intro x;simp)
  · change star (planeTranspose U.toContinuousLinearEquiv.toContinuousLinearMap)=
      planeTranspose U.symm.toContinuousLinearEquiv.toContinuousLinearMap
    rw [← planeTranspose_star,star_eq_adjoint,U.adjoint_eq_symm]

def LeftPlaneModel (H : ℂ × ℂ → ℂ) (a : Plane) (W : ℂ × ℂ → PlaneEnd) : Prop :=
  ∀ p : DiscData, AnalyticAt ℂ W p.val ∧ ‖W p.val‖≤1 ∧
    ∃ V : PlaneEndˣ, (V:PlaneEnd)=1-pencil p.val.1 p.val.2*W p.val ∧
      H p+1=2*⟪a,(↑V⁻¹:PlaneEnd) a⟫_ℂ

theorem transpose_plane_model {H : ℂ × ℂ → ℂ} {a : Plane} {W : ℂ × ℂ → PlaneEnd}
    (h : PlaneModel H a W) : LeftPlaneModel H (conjugatePlane a) (fun p => planeTranspose (W p)) := by
  intro p
  obtain ⟨hol,ctr,V,hV,hcoef⟩ := h p
  refine ⟨(planeTransposeL.analyticAt _).comp (f:=W) hol,
    (planeTranspose_norm _).le.trans ctr,transposeUnit V,?_,?_⟩
  · change planeTranspose (V:PlaneEnd)=_
    rw [hV,planeTranspose_sub,planeTranspose_one,planeTranspose_mul,planeTranspose_pencil]
  · change H p+1=2*⟪conjugatePlane a,planeTranspose (↑V⁻¹:PlaneEnd) (conjugatePlane a)⟫_ℂ
    rw [planeTranspose_moment,hcoef]

end Bidisc.Agler
#print axioms Bidisc.Agler.transpose_polar
#print axioms Bidisc.Agler.transpose_plane_model
