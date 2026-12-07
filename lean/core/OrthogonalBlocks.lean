import ActivePlane
/-! Split an ambient Hilbert space along the active plane and its orthogonal
complement so that the coordinate pencil is genuinely block-diagonal. -/
noncomputable section
namespace Bidisc.Agler
open ContinuousLinearMap
open scoped InnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

abbrev ActiveRange (J : Plane →ₗᵢ[ℂ] SumSpace E F) := LinearMap.range J.toLinearMap
abbrev Exterior (J : Plane →ₗᵢ[ℂ] SumSpace E F) := (ActiveRange J)ᗮ

private def changeFirst {A B G : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (u : A ≃ₗᵢ[ℂ] B) : SumSpace A G ≃ₗᵢ[ℂ] SumSpace B G where
  toFun x := WithLp.toLp 2 (u x.fst,x.snd)
  invFun x := WithLp.toLp 2 (u.symm x.fst,x.snd)
  left_inv x := by simp; rfl
  right_inv x := by simp; rfl
  map_add' x y := by simp; rfl
  map_smul' c x := by simp; rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖WithLp.toLp 2 (u x.fst,x.snd)‖^2 = ‖x‖^2
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2 x]
    change ‖u x.fst‖^2 + ‖x.snd‖^2 = _
    rw [u.norm_map]

def activeDecomp (J : Plane →ₗᵢ[ℂ] SumSpace E F) :
    SumSpace E F ≃ₗᵢ[ℂ] SumSpace Plane (Exterior J) := by
  letI : CompleteSpace (ActiveRange J) := FiniteDimensional.complete ℂ _
  exact (ActiveRange J).orthogonalDecomposition.trans (changeFirst J.equivRange.symm)

theorem activeDecomp_symm (J : Plane →ₗᵢ[ℂ] SumSpace E F) (x : Plane) (y : Exterior J) :
    (activeDecomp J).symm (WithLp.toLp 2 (x,y)) = J x + y.val := by
  simp [activeDecomp,changeFirst]
  rfl

theorem preserves_exterior (J : Plane →ₗᵢ[ℂ] SumSpace E F)
    (h : ∀ z w : ℂ, ∀ x : Plane, pencil z w (J x) = J (pencil z w x))
    (z w : ℂ) : ∀ v ∈ Exterior J, pencil z w v ∈ Exterior J := by
  intro v hv
  rw [Submodule.mem_orthogonal]
  rintro x ⟨a,rfl⟩
  change ⟪J a,pencil z w v⟫_ℂ=0
  rw [← adjoint_inner_left,pencil_adjoint,h]
  exact ((ActiveRange J).mem_orthogonal v).1 hv _ (LinearMap.mem_range_self _ _)

def exteriorPencil (J : Plane →ₗᵢ[ℂ] SumSpace E F)
    (h : ∀ z w : ℂ, ∀ x : Plane, pencil z w (J x) = J (pencil z w x))
    (z w : ℂ) : Exterior J →L[ℂ] Exterior J := (pencil z w).restrict (preserves_exterior J h z w)

theorem exteriorPencil_norm (J : Plane →ₗᵢ[ℂ] SumSpace E F)
    (h : ∀ z w : ℂ, ∀ x : Plane, pencil z w (J x) = J (pencil z w x))
    (z w : ℂ) : ‖exteriorPencil J h z w‖≤max ‖z‖ ‖w‖ := by
  apply (exteriorPencil J h z w).opNorm_le_bound (le_max_of_le_left (norm_nonneg _))
  intro x
  change ‖pencil z w x.val‖≤_
  exact ((pencil (E:=E) (F:=F) z w).le_opNorm x.val).trans
    (mul_le_mul_of_nonneg_right (pencil_norm (E:=E) (F:=F) z w) (norm_nonneg x.val))

theorem diagonal_decomposition (J : Plane →ₗᵢ[ℂ] SumSpace E F)
    (h : ∀ z w : ℂ, ∀ x : Plane, pencil z w (J x) = J (pencil z w x))
    (z w : ℂ) (a : SumSpace Plane (Exterior J)) :
    pencil z w ((activeDecomp J).symm a) = (activeDecomp J).symm
      (block (pencil z w) (exteriorPencil J h z w) a) := by
  change pencil z w ((activeDecomp J).symm (WithLp.toLp 2 (a.fst,a.snd))) =
    (activeDecomp J).symm (WithLp.toLp 2 (pencil z w a.fst, exteriorPencil J h z w a.snd))
  rw [activeDecomp_symm,activeDecomp_symm,map_add,h]
  rfl

end Bidisc.Agler
#print axioms Bidisc.Agler.diagonal_decomposition
