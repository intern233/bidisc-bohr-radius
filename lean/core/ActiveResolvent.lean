import HerglotzResolvent
import PlanePadding

/-! An unconditional two-direction compression for the bidisc Herglotz model,
including the degenerate coordinate-state cases. -/
noncomputable section
namespace Bidisc.Agler
open Optim.BohrRadius Optim.BohrRadius.PositiveReal ContinuousLinearMap
open scoped InnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The 2-by-2 compression of the state unitary along the active isometry. -/
def compression (W : SumSpace E F ≃ₗᵢ[ℂ] SumSpace E F) (J : Plane →ₗᵢ[ℂ] SumSpace E F) :
    Plane →L[ℂ] Plane := J.toContinuousLinearMap.adjoint.comp
      (W.toContinuousLinearEquiv.toContinuousLinearMap.comp J.toContinuousLinearMap)

theorem compression_contractive (W : SumSpace E F ≃ₗᵢ[ℂ] SumSpace E F)
    (J : Plane →ₗᵢ[ℂ] SumSpace E F) : ‖compression W J‖ ≤ 1 := by
  have hj : ‖J.toContinuousLinearMap‖ ≤ 1 :=
    J.toContinuousLinearMap.opNorm_le_bound zero_le_one (by intro x; simp)
  have hja : ‖J.toContinuousLinearMap.adjoint‖ ≤ 1 := by simpa using hj
  apply (compression W J).opNorm_le_bound zero_le_one
  intro x
  change ‖J.toContinuousLinearMap.adjoint (W (J x))‖ ≤ 1*‖x‖
  calc
    _ ≤ ‖J.toContinuousLinearMap.adjoint‖*‖W (J x)‖ := le_opNorm _ _
    _ ≤ 1*‖x‖ := by rw [W.norm_map,J.norm_map]; gcongr

private theorem pad_inverse (U : RawSpace E F ≃ₗᵢ[ℂ] RawSpace E F) (v : RawSpace E F)
    {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (D : (RawSpace E F →L[ℂ] RawSpace E F)ˣ)
    (hd : (D : RawSpace E F →L[ℂ] RawSpace E F) = 1 -
      (block (pencil z w) (pencil z w)) * U.toContinuousLinearEquiv.toContinuousLinearMap) :
    ∃ A : (PaddedSpace E F →L[ℂ] PaddedSpace E F)ˣ,
      (A : PaddedSpace E F →L[ℂ] PaddedSpace E F) = 1 -
        pencil z w * (padUnitary U).toContinuousLinearEquiv.toContinuousLinearMap ∧
      (↑A⁻¹ : PaddedSpace E F →L[ℂ] PaddedSpace E F) (pad v) =
        pad ((↑D⁻¹ : RawSpace E F →L[ℂ] RawSpace E F) v) := by
  let W := (padUnitary U).toContinuousLinearEquiv.toContinuousLinearMap
  let Z : PaddedSpace E F →L[ℂ] PaddedSpace E F := pencil z w
  have hW : ‖W‖ ≤ 1 := W.opNorm_le_bound zero_le_one (by intro x; simp [W])
  have hZW : ‖Z*W‖ < 1 := (norm_mul_le Z W).trans_lt
    ((mul_le_of_le_one_right (norm_nonneg _) hW).trans_lt ((pencil_norm z w).trans_lt (max_lt hz hw)))
  let A := Units.oneSub (Z*W) hZW
  have hA : (A : PaddedSpace E F →L[ℂ] PaddedSpace E F) = 1-Z*W := Units.val_oneSub _ _
  have intertwine (x : RawSpace E F) : (A : PaddedSpace E F →L[ℂ] PaddedSpace E F) (pad x) = pad ((D : RawSpace E F →L[ℂ] RawSpace E F) x) := by
    rw [hd,hA]
    change pad x - pencil z w (padUnitary U (pad x)) = pad (x - block (pencil z w) (pencil z w) (U x))
    rw [padUnitary_pad,pencil_pad,map_sub]
  let g := (↑D⁻¹ : RawSpace E F →L[ℂ] RawSpace E F) v
  have dg : (D : RawSpace E F →L[ℂ] RawSpace E F) g = v := by
    change (D : RawSpace E F →L[ℂ] RawSpace E F) ((↑D⁻¹ : RawSpace E F →L[ℂ] RawSpace E F) v) = v
    rw [← mul_apply_eq_comp,Units.mul_inv,one_apply_eq_self]
  have fix := intertwine g
  rw [dg] at fix
  refine ⟨A,hA,?_⟩
  rw [← fix,← mul_apply_eq_comp,Units.inv_mul,one_apply_eq_self]

/-- The model, its mass coordinates, the rank-two compression and the
commuting orthogonal projection, together with the full scalar resolvent. -/
def ActiveModel (H : ℂ × ℂ → ℂ) (E F : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] : Prop :=
  ∃ (W : PaddedSpace E F ≃ₗᵢ[ℂ] PaddedSpace E F) (v : PaddedSpace E F)
    (J : Plane →ₗᵢ[ℂ] PaddedSpace E F),
    ‖v‖=1 ∧ ‖v.fst‖^2+‖v.snd‖^2=1 ∧
    J (WithLp.toLp 2 ((‖v.fst‖:ℂ),(‖v.snd‖:ℂ))) = v ∧
    (∀ z w : ℂ, ∀ x : Plane, pencil z w (J x) = J (pencil z w x)) ∧
    (∀ z w : ℂ, Commute (pencil z w) (activeProj J)) ∧ ‖compression W J‖ ≤ 1 ∧
    ∀ p : DiscData, ∃ D : (PaddedSpace E F →L[ℂ] PaddedSpace E F)ˣ,
      (D : PaddedSpace E F →L[ℂ] PaddedSpace E F) =
        1-pencil p.val.1 p.val.2 * W.toContinuousLinearEquiv.toContinuousLinearMap ∧
      H p + 1 = 2*⟪v,(↑D⁻¹ : PaddedSpace E F →L[ℂ] PaddedSpace E F) v⟫_ℂ

theorem normalized_active_model {H : ℂ × ℂ → ℂ} (h : Normalized H) :
    ∃ (K L : Kernel DiscData) (hK : Fact K.PosSemidef) (hL : Fact L.PosSemidef),
      letI := hK
      letI := hL
      ActiveModel H (RKHS.OfKernel K) (RKHS.OfKernel L) := by
  obtain ⟨K,L,hK,hL,U,u,hu,Hval⟩ := normalized_herglotz_resolvent_reversed h
  let _ := hK
  let _ := hL
  let v := pad u
  have hv : ‖v‖=1 := (pad.norm_map u).trans hu
  obtain ⟨J,hJ,compat⟩ := padded_active_plane u
  have masses : ‖v.fst‖^2+‖v.snd‖^2=1 := by rw [← WithLp.prod_norm_sq_eq_of_L2,hv]; norm_num
  refine ⟨K,L,hK,hL,padUnitary U,v,J,hv,masses,hJ,compat,activeProj_pencil J compat,
    compression_contractive _ _,?_⟩
  intro p
  obtain ⟨D,hd,val⟩ := Hval p
  obtain ⟨A,hA,act⟩ := pad_inverse U u p.property.1 p.property.2 D hd
  refine ⟨A,hA,?_⟩
  change H p + 1 = 2*⟪pad u,(↑A⁻¹ : _ →L[ℂ] _) (pad u)⟫_ℂ
  rw [act,(pad (E:=RKHS.OfKernel K) (F:=RKHS.OfKernel L)).inner_map_map u ((↑D⁻¹ : _ →L[ℂ] _) u)]
  exact val

end Bidisc.Agler
#print axioms Bidisc.Agler.normalized_active_model
