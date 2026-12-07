import ActivePlane
/-! Enlarge each bidisc coordinate subspace by one dormant dimension,
retaining the original two-coordinate resolvent and adding spare directions
when a coordinate mass vanishes. -/
noncomputable section
namespace Bidisc.Agler
open ContinuousLinearMap
open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

abbrev RawSpace (E F : Type*) := SumSpace (SumSpace E F) (SumSpace E F)
abbrev PaddedHalf (E : Type*) := SumSpace (SumSpace E E) ℂ
abbrev PaddedSpace (E F : Type*) := SumSpace (PaddedHalf E) (PaddedHalf F)

def padEquiv : SumSpace (RawSpace E F) Plane ≃ₗᵢ[ℂ] PaddedSpace E F where
  toFun x := WithLp.toLp 2
    (WithLp.toLp 2 (WithLp.toLp 2 (x.fst.fst.fst,x.fst.snd.fst),x.snd.fst),
     WithLp.toLp 2 (WithLp.toLp 2 (x.fst.fst.snd,x.fst.snd.snd),x.snd.snd))
  invFun x := WithLp.toLp 2
    (WithLp.toLp 2 (WithLp.toLp 2 (x.fst.fst.fst,x.snd.fst.fst),
                    WithLp.toLp 2 (x.fst.fst.snd,x.snd.fst.snd)),
     WithLp.toLp 2 (x.fst.snd,x.snd.snd))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [WithLp.prod_norm_sq_eq_of_L2]
    change (‖x.fst.fst.fst‖^2 + ‖x.fst.snd.fst‖^2 + ‖x.snd.fst‖^2) +
      (‖x.fst.fst.snd‖^2 + ‖x.fst.snd.snd‖^2 + ‖x.snd.snd‖^2) = _
    ring

def pad : RawSpace E F →ₗᵢ[ℂ] PaddedSpace E F where
  toFun x := padEquiv (WithLp.toLp 2 (x,0))
  map_add' x y := by
    rw [← map_add]
    apply congrArg padEquiv
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext rfl (zero_add (0:Plane)).symm
  map_smul' c x := by
    rw [← map_smul]
    apply congrArg padEquiv
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext rfl (smul_zero c).symm
  norm_map' x := (padEquiv.norm_map _).trans (WithLp.norm_toLp_fst 2 _ _ _)

private def unitaryWithIdentity (U : RawSpace E F ≃ₗᵢ[ℂ] RawSpace E F) :
    SumSpace (RawSpace E F) Plane ≃ₗᵢ[ℂ] SumSpace (RawSpace E F) Plane where
  toFun x := WithLp.toLp 2 (U x.fst,x.snd)
  invFun x := WithLp.toLp 2 (U.symm x.fst,x.snd)
  left_inv x := by simp; rfl
  right_inv x := by simp; rfl
  map_add' x y := by simp; rfl
  map_smul' c x := by simp; rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖WithLp.toLp 2 (U x.fst,x.snd)‖^2 = ‖x‖^2
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2 x]
    change ‖U x.fst‖^2 + ‖x.snd‖^2 = ‖x.fst‖^2+‖x.snd‖^2
    rw [U.norm_map]

def padUnitary (U : RawSpace E F ≃ₗᵢ[ℂ] RawSpace E F) :
    PaddedSpace E F ≃ₗᵢ[ℂ] PaddedSpace E F :=
  (padEquiv.symm.trans (unitaryWithIdentity U)).trans padEquiv

@[simp] theorem padUnitary_pad (U : RawSpace E F ≃ₗᵢ[ℂ] RawSpace E F) (x : RawSpace E F) :
    padUnitary U (pad x) = pad (U x) := rfl

@[simp] theorem pencil_pad (z w : ℂ) (x : RawSpace E F) :
    pencil z w (pad x) = pad (block (pencil z w) (pencil z w) x) := by
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext <;> apply (WithLp.equiv 2 _).injective <;> apply Prod.ext
  · rfl
  · exact smul_zero _
  · rfl
  · exact smul_zero _

def spare (E : Type*) [NormedAddCommGroup E] : PaddedHalf E := WithLp.toLp 2 (0,1)

omit [InnerProductSpace ℂ E] in
theorem norm_spare : ‖spare E‖=1 := by
  change ‖WithLp.toLp 2 ((0:SumSpace E E),(1:ℂ))‖=1
  rw [WithLp.norm_toLp_snd,norm_one]

theorem padded_active_plane (v : RawSpace E F) :
    ∃ J : Plane →ₗᵢ[ℂ] PaddedSpace E F,
      J (WithLp.toLp 2 ((‖(pad v).fst‖:ℂ),(‖(pad v).snd‖:ℂ))) = pad v ∧
      ∀ z w : ℂ, ∀ x : Plane, pencil z w (J x) = J (pencil z w x) :=
  exists_active_plane (pad v) (spare E) (spare F) norm_spare norm_spare

end Bidisc.Agler
#print axioms Bidisc.Agler.padded_active_plane
