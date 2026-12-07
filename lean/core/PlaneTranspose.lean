import PlaneMatrix
import Mathlib.Analysis.Analytic.Linear
noncomputable section
namespace Bidisc.Agler
open ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

def conjugatePlane (x : Plane) : Plane := WithLp.toLp 2 (conj x.fst,conj x.snd)
@[simp] theorem conjugatePlane_twice (x : Plane) : conjugatePlane (conjugatePlane x)=x := by
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · exact Complex.conj_conj _
  · exact Complex.conj_conj _
@[simp] theorem conjugatePlane_norm (x : Plane) : ‖conjugatePlane x‖=‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  change ‖conj x.fst‖^2+‖conj x.snd‖^2=_
  rw [Complex.norm_conj,Complex.norm_conj]

def planeTranspose (A : Plane →L[ℂ] Plane) : Plane →L[ℂ] Plane :=
  planeMatrix (A (planeBasis 0)).fst (A (planeBasis 0)).snd
    (A (planeBasis 1)).fst (A (planeBasis 1)).snd

theorem planeTranspose_moment (A : Plane →L[ℂ] Plane) (x y : Plane) :
    ⟪conjugatePlane x,planeTranspose A (conjugatePlane y)⟫_ℂ=⟪y,A x⟫_ℂ := by
  conv_rhs => rw [matrix_columns A]
  rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  change ((A (planeBasis 0)).fst*conj y.fst+(A (planeBasis 0)).snd*conj y.snd)*conj (conj x.fst) +
    ((A (planeBasis 1)).fst*conj y.fst+(A (planeBasis 1)).snd*conj y.snd)*conj (conj x.snd) =
    ((A (planeBasis 0)).fst*x.fst+(A (planeBasis 1)).fst*x.snd)*conj y.fst+
    ((A (planeBasis 0)).snd*x.fst+(A (planeBasis 1)).snd*x.snd)*conj y.snd
  rw [Complex.conj_conj,Complex.conj_conj]; ring

theorem transpose_ext {A B : Plane →L[ℂ] Plane}
    (he : ∀ x y : Plane, ⟪conjugatePlane x,A (conjugatePlane y)⟫_ℂ =
      ⟪conjugatePlane x,B (conjugatePlane y)⟫_ℂ) : A=B := by
  ext1 y
  apply ext_inner_left ℂ
  intro x
  simpa only [conjugatePlane_twice] using he (conjugatePlane x) (conjugatePlane y)

theorem planeTranspose_invol (A : Plane →L[ℂ] Plane) : planeTranspose (planeTranspose A)=A := by
  apply transpose_ext
  intro x y
  rw [planeTranspose_moment]
  simpa only [conjugatePlane_twice] using planeTranspose_moment A (conjugatePlane y) (conjugatePlane x)

theorem planeTranspose_mul (A B : Plane →L[ℂ] Plane) :
    planeTranspose (A*B)=planeTranspose B*planeTranspose A := by
  apply transpose_ext
  intro x y
  rw [planeTranspose_moment]
  change ⟪y,A (B x)⟫_ℂ=⟪conjugatePlane x,planeTranspose B (planeTranspose A (conjugatePlane y))⟫_ℂ
  have e := planeTranspose_moment B x (conjugatePlane (planeTranspose A (conjugatePlane y)))
  rw [conjugatePlane_twice] at e
  rw [e]
  have f := planeTranspose_moment A (B x) y
  rw [← f]
  rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  change (planeTranspose A (conjugatePlane y)).fst*conj (conj (B x).fst)+
    (planeTranspose A (conjugatePlane y)).snd*conj (conj (B x).snd) =
    (B x).fst*conj (conj (planeTranspose A (conjugatePlane y)).fst) +
    (B x).snd*conj (conj (planeTranspose A (conjugatePlane y)).snd)
  simp only [Complex.conj_conj];ring

theorem planeTranspose_pencil (z w : ℂ) :
    planeTranspose (pencil (E:=ℂ) (F:=ℂ) z w)=pencil z w := by
  apply transpose_ext
  intro x y
  rw [planeTranspose_moment,WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  change z*x.fst*conj y.fst+w*x.snd*conj y.snd =
    z*conj y.fst*conj (conj x.fst)+w*conj y.snd*conj (conj x.snd)
  simp only [Complex.conj_conj]; ring

theorem planeTranspose_bound (A : Plane →L[ℂ] Plane) : ‖planeTranspose A‖≤‖A‖ := by
  apply (planeTranspose A).opNorm_le_bound (norm_nonneg A)
  intro x
  let y := planeTranspose A x
  by_cases hy : ‖y‖=0
  · change ‖y‖≤_
    rw [hy]; positivity
  have e := planeTranspose_moment A (conjugatePlane y) (conjugatePlane x)
  rw [conjugatePlane_twice,conjugatePlane_twice] at e
  change ⟪y,y⟫_ℂ=_ at e
  have h : ‖y‖^2 ≤ ‖x‖*(‖A‖*‖y‖) := calc
    _ = ‖⟪y,y⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K]; simp
    _ = ‖⟪conjugatePlane x,A (conjugatePlane y)⟫_ℂ‖ := congrArg norm e
    _ ≤ ‖conjugatePlane x‖*‖A (conjugatePlane y)‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖*(‖A‖*‖y‖) := by
      rw [conjugatePlane_norm]
      exact mul_le_mul_of_nonneg_left (by simpa only [conjugatePlane_norm] using A.le_opNorm (conjugatePlane y)) (norm_nonneg _)
  change ‖y‖≤_
  have hy' := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
  exact (le_of_mul_le_mul_right (show ‖y‖*‖y‖≤(‖A‖*‖x‖)*‖y‖ by nlinarith) hy')

theorem planeTranspose_norm (A : Plane →L[ℂ] Plane) : ‖planeTranspose A‖=‖A‖ := by
  exact le_antisymm (planeTranspose_bound A) (by simpa only [planeTranspose_invol] using planeTranspose_bound (planeTranspose A))

def planeTransposeL : (Plane →L[ℂ] Plane) →L[ℂ] (Plane →L[ℂ] Plane) :=
  LinearMap.toContinuousLinearMap
    { toFun := planeTranspose
      map_add' := by
        intro A B
        apply transpose_ext
        intro x y
        simp only [add_apply,planeTranspose_moment,inner_add_right]
      map_smul' := by
        intro c A
        apply transpose_ext
        intro x y
        simp only [RingHom.id_apply,smul_apply,planeTranspose_moment,inner_smul_right] }

end Bidisc.Agler
#print axioms Bidisc.Agler.planeTranspose_norm
#print axioms Bidisc.Agler.planeTranspose_mul
