import ActiveTransfer
import JointActive

/-! The full bidisc Herglotz realization on a genuine two-dimensional
Hilbert space, with its constant matrix equal to the specified compression. -/
noncomputable section
namespace Bidisc.Agler
open ContinuousLinearMap Optim.BohrRadius Optim.BohrRadius.PositiveReal
set_option maxHeartbeats 2400000
open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def PlaneModel (H : ℂ × ℂ → ℂ) (a : Plane) (W : ℂ × ℂ → (Plane →L[ℂ] Plane)) : Prop :=
  ∀ p : DiscData, AnalyticAt ℂ W p.val ∧ ‖W p.val‖≤1 ∧
    ∃ V : (Plane →L[ℂ] Plane)ˣ, (V : Plane →L[ℂ] Plane) = 1-W p.val*pencil p.val.1 p.val.2 ∧
      H p+1 = 2*⟪a,(↑V⁻¹ : Plane →L[ℂ] Plane) a⟫_ℂ

theorem pad_original_inverse (U : RawSpace E F ≃ₗᵢ[ℂ] RawSpace E F) (v : RawSpace E F)
    (p : DiscData) (D : (RawSpace E F →L[ℂ] RawSpace E F)ˣ)
    (hd : (D : RawSpace E F →L[ℂ] RawSpace E F)=1-originalStep U p.val.1 p.val.2) :
    ∃ M : (PaddedSpace E F →L[ℂ] PaddedSpace E F)ˣ,
      (M : PaddedSpace E F →L[ℂ] PaddedSpace E F)=1-paddedStep U p.val.1 p.val.2 ∧
      (↑M⁻¹ : PaddedSpace E F →L[ℂ] PaddedSpace E F) (pad v) =
        pad ((↑D⁻¹ : RawSpace E F →L[ℂ] RawSpace E F) v) := by
  let V := (padUnitary U).toContinuousLinearEquiv.toContinuousLinearMap
  let Z : PaddedSpace E F →L[ℂ] PaddedSpace E F := pencil p.val.1 p.val.2
  have hV : ‖V‖≤1 := V.opNorm_le_bound zero_le_one (by intro x; simp [V])
  have hZ : ‖Z‖<1 := (pencil_norm _ _).trans_lt (max_lt p.property.1 p.property.2)
  let M := Units.oneSub (V*Z) ((norm_mul_le V Z).trans_lt
    ((mul_le_of_le_one_left (norm_nonneg Z) hV).trans_lt hZ))
  have hM : (M : PaddedSpace E F →L[ℂ] PaddedSpace E F) = 1-paddedStep U p.val.1 p.val.2 :=
    Units.val_oneSub _ _
  have he (x : RawSpace E F) : (M : PaddedSpace E F →L[ℂ] PaddedSpace E F) (pad x) =
      pad ((D : RawSpace E F →L[ℂ] RawSpace E F) x) := by
    rw [hM,hd]
    change pad x - padUnitary U (pencil p.val.1 p.val.2 (pad x)) =
      pad (x-U (block (pencil p.val.1 p.val.2) (pencil p.val.1 p.val.2) x))
    rw [pencil_pad,padUnitary_pad,map_sub]
  have sol := he ((↑D⁻¹ : RawSpace E F →L[ℂ] RawSpace E F) v)
  rw [← mul_apply_eq_comp,Units.mul_inv,one_apply_eq_self] at sol
  refine ⟨M,hM,?_⟩
  rw [← sol,← mul_apply_eq_comp,Units.inv_mul,one_apply_eq_self]

/-- Joint-witness version: the original state, the prescribed active
embedding, and the original U of the Gram argument are retained. -/
theorem plane_model_of_given {H : ℂ × ℂ → ℂ}
    (U : RawSpace E F ≃ₗᵢ[ℂ] RawSpace E F) (v : RawSpace E F)
    (J : Plane →ₗᵢ[ℂ] PaddedSpace E F) (a : Plane) (hA : J a=pad v)
    (hJ : ∀ z w : ℂ, ∀ x : Plane, pencil z w (J x) = J (pencil z w x))
    (hval : ∀ p : DiscData, ∃ D : (RawSpace E F →L[ℂ] RawSpace E F)ˣ,
      (D : RawSpace E F →L[ℂ] RawSpace E F) = 1-originalStep U p.val.1 p.val.2 ∧
      H p+1=2*⟪v,(↑D⁻¹ : RawSpace E F →L[ℂ] RawSpace E F) v⟫_ℂ) :
    ∃ W : ℂ × ℂ → (Plane →L[ℂ] Plane), W 0=compression (padUnitary U) J ∧ PlaneModel H a W := by
  obtain ⟨W,hzero,val⟩ := analytic_active_transfer (padUnitary U) J hJ
  refine ⟨W,hzero,?_⟩
  intro p
  obtain ⟨D,hd,hr⟩ := hval p
  obtain ⟨M,hm,act⟩ := pad_original_inverse U v p D hd
  obtain ⟨hhol,hctr,happly⟩ := val p p.property.1 p.property.2
  obtain ⟨V,hV,coef⟩ := happly M hm
  have eq := coef a a
  rw [hA,act,(pad (E:=E) (F:=F)).inner_map_map v ((↑D⁻¹ : RawSpace E F →L[ℂ] RawSpace E F) v)] at eq
  exact ⟨hhol,hctr,V,hV,hr.trans (congrArg (fun t : ℂ => 2*t) eq)⟩

/-- Unconditional two-dimensional Schur transfer realization of every
normalized holomorphic positive-real H on the bidisc, with nonnegative
real state coordinates. -/
theorem normalized_plane_model {H : ℂ × ℂ → ℂ} (h : Normalized H) :
    ∃ (s t : ℝ) (W : ℂ × ℂ → (Plane →L[ℂ] Plane)), 0≤s ∧ 0≤t ∧ s^2+t^2=1 ∧
      PlaneModel H (WithLp.toLp 2 ((s:ℂ),(t:ℂ))) W := by
  obtain ⟨K,L,hK,hL,U,v,hv,val⟩ := normalized_herglotz_resolvent h
  let _ := hK
  let _ := hL
  obtain ⟨J,base,hJ⟩ := padded_active_plane v
  obtain ⟨W,_,ready⟩ := plane_model_of_given U v J _ base hJ val
  refine ⟨_,_,W,norm_nonneg _,norm_nonneg _,?_,ready⟩
  rw [← WithLp.prod_norm_sq_eq_of_L2,pad.norm_map,hv]
  norm_num

end Bidisc.Agler
#print axioms Bidisc.Agler.plane_model_of_given
#print axioms Bidisc.Agler.normalized_plane_model
