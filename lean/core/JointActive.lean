import CayleyNormalized
import PlanePadding
/-! Transfer a *given*, joint feature-unitary witness to the padded active
model without changing the state or its coordinate masses. -/
noncomputable section
namespace Bidisc.Agler
open Optim.BohrRadius ContinuousLinearMap
open scoped InnerProductSpace
variable {K L : Kernel DiscData} [Fact K.PosSemidef] [Fact L.PosSemidef]

def kernelVector (K L : Kernel DiscData) [Fact K.PosSemidef] [Fact L.PosSemidef] (p : DiscData) :
    DoubleState K L := WithLp.toLp 2 (state K L p,0)

/-- A joint state recurrence yields the original-order resolvent for precisely
its specified U and v, so the coefficient Gram constraints refer to that U. -/
theorem given_unitary_resolvent {H : ℂ × ℂ → ℂ} (o : DiscData)
    (U : DoubleState K L ≃ₗᵢ[ℂ] DoubleState K L)
    (hval : ∀ i : DiscData, H i+1=2*⟪state K L o,state K L i⟫_ℂ)
    (hU : ∀ i : DiscData, U (WithLp.toLp 2 (variableState (fun p : DiscData => p.val.1)
      (fun p : DiscData => p.val.2) K L i,(0:State K L))) =
        WithLp.toLp 2 (state K L i-state K L o,0)) (p : DiscData) :
    ∃ D : (DoubleState K L →L[ℂ] DoubleState K L)ˣ,
      (D : DoubleState K L →L[ℂ] DoubleState K L) =
          1-U.toContinuousLinearEquiv.toContinuousLinearMap*fullPencil K L p.val.1 p.val.2 ∧
      H p+1 = 2*⟪kernelVector K L o,
        (↑D⁻¹ : DoubleState K L →L[ℂ] DoubleState K L) (kernelVector K L o)⟫_ℂ := by
  let X := U.toContinuousLinearEquiv.toContinuousLinearMap
  let Z := fullPencil K L p.val.1 p.val.2
  have hX : ‖X‖ ≤ 1 := X.opNorm_le_bound zero_le_one (by intro v; simp [X])
  have hz : ‖Z‖ ≤ max ‖p.val.1‖ ‖p.val.2‖ := block_norm _ _ (le_max_of_le_left (norm_nonneg _))
    (pencil_norm _ _) (pencil_norm _ _)
  have hXZ : ‖X*Z‖<1 := (norm_mul_le X Z).trans_lt
    ((mul_le_of_le_one_left (norm_nonneg Z) hX).trans_lt (hz.trans_lt (max_lt p.property.1 p.property.2)))
  let D := Units.oneSub (X*Z) hXZ
  have hd : (D : DoubleState K L →L[ℂ] DoubleState K L) = 1-X*Z := Units.val_oneSub _ _
  have fix : (D : DoubleState K L →L[ℂ] DoubleState K L) (kernelVector K L p) = kernelVector K L o := by
    rw [hd]
    change kernelVector K L p - U (Z (kernelVector K L p)) = kernelVector K L o
    have hzv : Z (kernelVector K L p) = WithLp.toLp 2 (variableState
        (fun q : DiscData => q.val.1) (fun q : DiscData => q.val.2) K L p,0) := by
      apply (WithLp.equiv 2 _).injective
      apply Prod.ext
      · rfl
      · exact map_zero (pencil p.val.1 p.val.2)
    rw [hzv,hU p]
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · change state K L p - (state K L p-state K L o) = state K L o
      abel
    · simp [kernelVector]
  have solve : (↑D⁻¹ : DoubleState K L →L[ℂ] DoubleState K L) (kernelVector K L o) = kernelVector K L p := by
    rw [← fix,← mul_apply_eq_comp,Units.inv_mul,one_apply_eq_self]
  refine ⟨D,hd,?_⟩
  rw [solve,hval p]
  simp [kernelVector,WithLp.prod_inner_apply]

/-- Padding leaves both masses of the original state equal to the norms
of its original two Gram features. -/
theorem kernel_masses (o : DiscData) :
    ‖(pad (kernelVector K L o)).fst‖ = ‖feature K o‖ ∧
    ‖(pad (kernelVector K L o)).snd‖ = ‖feature L o‖ := by
  constructor
  · change ‖WithLp.toLp 2 (WithLp.toLp 2 (feature K o,(0:RKHS.OfKernel K)),(0:ℂ))‖=_
    rw [WithLp.norm_toLp_fst,WithLp.norm_toLp_fst]
  · change ‖WithLp.toLp 2 (WithLp.toLp 2 (feature L o,(0:RKHS.OfKernel L)),(0:ℂ))‖=_
    rw [WithLp.norm_toLp_fst,WithLp.norm_toLp_fst]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def originalStep (U : RawSpace E F ≃ₗᵢ[ℂ] RawSpace E F) (z w : ℂ) :
    RawSpace E F →L[ℂ] RawSpace E F :=
  U.toContinuousLinearEquiv.toContinuousLinearMap * block (pencil z w) (pencil z w)

def paddedStep (U : RawSpace E F ≃ₗᵢ[ℂ] RawSpace E F) (z w : ℂ) :
    PaddedSpace E F →L[ℂ] PaddedSpace E F :=
  (padUnitary U).toContinuousLinearEquiv.toContinuousLinearMap * pencil z w

/-- The original state embeds isometrically; every power in the original UZ
order is intertwined, for every two complex scalar arguments. -/
theorem pad_mixed_powers (U : RawSpace E F ≃ₗᵢ[ℂ] RawSpace E F) (z w : ℂ)
    (n : ℕ) (v : RawSpace E F) :
    ((paddedStep U z w)^n) (pad v) =
      pad (((originalStep U z w)^n) v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    change padUnitary U (pencil z w (((paddedStep U z w)^n) (pad v))) =
      pad (U (block (pencil z w) (pencil z w) (((originalStep U z w)^n) v)))
    rw [ih,pencil_pad,padUnitary_pad]

/-- Hence every scalar directional moment is preserved for the same feature
state and the same U, including the exact mass/Gram dependencies. -/
theorem pad_mixed_moments (U : RawSpace E F ≃ₗᵢ[ℂ] RawSpace E F) (z w : ℂ)
    (n : ℕ) (v : RawSpace E F) :
    ⟪pad v,((paddedStep U z w)^n) (pad v)⟫_ℂ =
      ⟪v,((originalStep U z w)^n) v⟫_ℂ := by
  rw [pad_mixed_powers]
  exact (pad (E:=E) (F:=F)).inner_map_map _ _

end Bidisc.Agler
#print axioms Bidisc.Agler.given_unitary_resolvent
#print axioms Bidisc.Agler.pad_mixed_moments
