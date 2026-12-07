import BidiscTransferLayers
import NormalizedGauge
import SCAngleData
import Mathlib.Analysis.Matrix.Order
noncomputable section
namespace BidiscBohr.SupportLayers
open Bidisc.Agler ContinuousLinearMap Matrix WithLp
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

/-- A coordinate-preserving identification of the genuine active Hilbert
plane with the indexed Hilbert space used by all matrix certificates. -/
def planeState : Plane ≃ₗᵢ[ℂ] State where
  toFun x := WithLp.toLp 2 ![x.fst,x.snd]
  invFun y := WithLp.toLp 2 (WithLp.ofLp y 0,WithLp.ofLp y 1)
  left_inv x := rfl
  right_inv y := by
    apply (WithLp.equiv 2 _).injective
    funext i
    fin_cases i <;> rfl
  map_add' x y := by
    apply (WithLp.equiv 2 _).injective
    funext i
    fin_cases i <;> rfl
  map_smul' c x := by
    apply (WithLp.equiv 2 _).injective
    funext i
    fin_cases i <;> rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2,Fin.sum_univ_two]
    rfl

def planeCoordinates : PlaneEnd ≃⋆ₐ[ℂ] Mat :=
  planeState.conjStarAlgEquiv.trans (Matrix.toEuclideanCLM (n:=Fin 2) (𝕜:=ℂ)).symm
def planeCoordinatesL : PlaneEnd →L[ℂ] Mat := planeCoordinates.toAlgEquiv.toLinearMap.toContinuousLinearMap

theorem coordinates_action (A : PlaneEnd) (x : Plane) :
    Matrix.toEuclideanCLM (n:=Fin 2) (𝕜:=ℂ) (planeCoordinates A) (planeState x) = planeState (A x) := by
  change Matrix.toEuclideanCLM (n:=Fin 2) (𝕜:=ℂ) ((Matrix.toEuclideanCLM (n:=Fin 2) (𝕜:=ℂ)).symm
    (planeState.conjStarAlgEquiv A)) (planeState x)=_
  rw [StarAlgEquiv.apply_symm_apply,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,planeState.symm_apply_apply]

theorem planeMatrix_coordinates (a b c d : ℂ) : planeCoordinates (planeMatrix a b c d)=!![a,b;c,d] := by
  apply (Matrix.toEuclideanCLM (n:=Fin 2) (𝕜:=ℂ)).injective
  ext1 y
  obtain ⟨x,rfl⟩ := planeState.surjective y
  change Matrix.toEuclideanCLM (n:=Fin 2) (𝕜:=ℂ) (planeCoordinates (planeMatrix a b c d)) (planeState x) = Matrix.toEuclideanCLM (n:=Fin 2) (𝕜:=ℂ) !![a,b;c,d] (planeState x)
  rw [coordinates_action]
  apply (WithLp.equiv 2 _).injective
  funext i
  fin_cases i
  · change a*x.fst+b*x.snd = ( (!![a,b;c,d] *ᵥ ![x.fst,x.snd]) 0 )
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · change c*x.fst+d*x.snd = ( (!![a,b;c,d] *ᵥ ![x.fst,x.snd]) 1 )
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]

theorem rotation_coordinates (θ : ℝ) :
    planeCoordinates (realRotation (Real.cos θ) (Real.sin θ))=SC.angleU θ := planeMatrix_coordinates _ _ _ _

theorem pencil_coordinates (p : ℂ × ℂ) : planeCoordinates (discPencil p)=coordinates p := by
  have m : discPencil p=planeMatrix p.1 0 0 p.2 := by
    ext1 x
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · change p.1*x.fst=p.1*x.fst+0*x.snd;ring
    · change p.2*x.snd=0*x.fst+p.2*x.snd;ring
  rw [m,planeMatrix_coordinates]
  ext i j;fin_cases i <;> fin_cases j <;> rfl

theorem coordinates_expectation (v : Plane) (A : PlaneEnd) :
    expectation (planeState v) (planeCoordinates A)=⟪v,A v⟫_ℂ := by
  change ⟪planeState v,Matrix.toEuclideanCLM (n:=Fin 2) (𝕜:=ℂ) (planeCoordinates A) (planeState v)⟫_ℂ=_
  rw [coordinates_action,planeState.inner_map_map]

theorem coordinates_trace (A : PlaneEnd) : (planeCoordinates A).trace=LinearMap.trace ℂ Plane A.toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner _ planeBasis,Fin.sum_univ_two]
  change (planeCoordinates A).trace=⟪planeBasis 0,A (planeBasis 0)⟫_ℂ+⟪planeBasis 1,A (planeBasis 1)⟫_ℂ
  conv_lhs => rw [matrix_columns A,planeMatrix_coordinates]
  rw [Matrix.trace_fin_two,planeBasis_zero,planeBasis_one,WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  change _ = (A (WithLp.toLp 2 (1,0))).fst*star (1:ℂ)+(A (WithLp.toLp 2 (1,0))).snd*star (0:ℂ)+
    ((A (WithLp.toLp 2 (0,1))).fst*star (0:ℂ)+(A (WithLp.toLp 2 (0,1))).snd*star (1:ℂ))
  simp

theorem coordinates_nonneg (A : PlaneEnd) (ha : 0≤A) : (planeCoordinates A).PosSemidef := by
  obtain ⟨B,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  rw [map_mul,map_star];exact Matrix.posSemidef_conjTranspose_mul_self _

end BidiscBohr.SupportLayers
#print axioms BidiscBohr.SupportLayers.coordinates_trace
#print axioms BidiscBohr.SupportLayers.rotation_coordinates
