import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.Linarith

/-! Energy conservation and the feedback Schur complement (page 3).
The variables `A,B,C,D` are four bounded blocks of a single isometry.
The state space `F` may be infinite-dimensional. No dilation theorem is assumed. -/

namespace Bidisc.Proof

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The energy identity for four blocks, written in the Hilbert sum norm. -/
def IsometricBlocks (A : E →L[𝕜] E) (B : F →L[𝕜] E)
    (C : E →L[𝕜] F) (D : F →L[𝕜] F) : Prop :=
  ∀ x y, ‖A x + B y‖ ^ 2 + ‖C x + D y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2

variable {A : E →L[𝕜] E} {B : F →L[𝕜] E}
    {C : E →L[𝕜] F} {D : F →L[𝕜] F}

/-- Every lower-right block of an isometry has operator norm at most one. -/
theorem IsometricBlocks.norm_state_le_one (h : IsometricBlocks A B C D) : ‖D‖ ≤ 1 := by
  apply D.opNorm_le_bound (by norm_num)
  intro y
  have h0 := h 0 y
  simp only [map_zero, zero_add, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h0
  rw [one_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖B y‖])

/-- If the internal feedback variable solves its state equation, the external
output cannot gain norm. This is a pointwise identity for the actual blocks. -/
theorem IsometricBlocks.feedback_norm_le (h : IsometricBlocks A B C D)
    (Z : F →L[𝕜] F) (hz : ‖Z‖ ≤ 1) (x : E) (y : F)
    (hy : C x + D (Z y) = y) : ‖A x + B (Z y)‖ ≤ ‖x‖ := by
  have he := h x (Z y)
  rw [hy] at he
  have hzy : ‖Z y‖ ≤ ‖y‖ := calc
    ‖Z y‖ ≤ ‖Z‖ * ‖y‖ := Z.le_opNorm y
    _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    _ = ‖y‖ := one_mul _
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    linarith [(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hzy])

/-- In a complete internal state space, a strict feedback contraction produces
a unique bounded solution operator and a contractive transfer operator. -/
theorem IsometricBlocks.exists_transfer (h : IsometricBlocks A B C D) [CompleteSpace F]
    (Z : F →L[𝕜] F) (hz : ‖Z‖ < 1) :
    ∃ Y : E →L[𝕜] F, (∀ x, C x + D (Z (Y x)) = Y x) ∧
      (∀ x y, C x + D (Z y) = y → y = Y x) ∧
      ‖A + B.comp (Z.comp Y)‖ ≤ 1 := by
  have hDZ : ‖D * Z‖ < 1 := calc
    ‖D * Z‖ ≤ ‖D‖ * ‖Z‖ := norm_mul_le _ _
    _ ≤ 1 * ‖Z‖ := mul_le_mul_of_nonneg_right h.norm_state_le_one (norm_nonneg _)
    _ = ‖Z‖ := one_mul _
    _ < 1 := hz
  let V := Units.oneSub (D * Z) hDZ
  let R : F →L[𝕜] F := ↑(V⁻¹)
  have hVR : (1 - D * Z) * R = 1 := V.val_inv
  have hRV : R * (1 - D * Z) = 1 := V.inv_val
  let Y : E →L[𝕜] F := R.comp C
  have hy (x : E) : C x + D (Z (Y x)) = Y x := by
    have ha := DFunLike.congr_fun hVR (C x)
    change Y x - D (Z (Y x)) = C x at ha
    rw [← ha]
    abel
  refine ⟨Y, hy, ?_, ?_⟩
  · intro x y he
    have eq' : (1 - D * Z) y = C x := by
      change y - D (Z y) = C x
      exact sub_eq_iff_eq_add.mpr he.symm
    have ha := DFunLike.congr_fun hRV y
    change R ((1 - D * Z) y) = y at ha
    rw [eq'] at ha
    exact ha.symm
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    simpa only [one_mul, add_apply, ContinuousLinearMap.comp_apply]
      using h.feedback_norm_le Z hz.le x (Y x) (hy x)

/-- An isometry of the Hilbert sum can always be written in the block form
appearing in the feedback theorem. The identities here determine the blocks. -/
theorem isometry_has_blocks
    (U : WithLp 2 (E × F) →ₗᵢ[𝕜] WithLp 2 (E × F)) :
    ∃ (A : E →L[𝕜] E) (B : F →L[𝕜] E) (C : E →L[𝕜] F) (D : F →L[𝕜] F),
      (∀ x y, U (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (A x + B y, C x + D y)) ∧
      IsometricBlocks A B C D := by
  let J := (WithLp.prodContinuousLinearEquiv 2 𝕜 E F).symm.toContinuousLinearMap
  let left := U.toContinuousLinearMap.comp (J.comp (ContinuousLinearMap.inl 𝕜 E F))
  let right := U.toContinuousLinearMap.comp (J.comp (ContinuousLinearMap.inr 𝕜 E F))
  let p := WithLp.fstL 2 𝕜 E F
  let q := WithLp.sndL 2 𝕜 E F
  refine ⟨p.comp left, p.comp right, q.comp left, q.comp right, ?_⟩
  have representation (x : E) (y : F) :
      U (WithLp.toLp 2 (x,y)) = WithLp.toLp 2
        (p (left x) + p (right y), q (left x) + q (right y)) := by
    have split : WithLp.toLp 2 (x, y) =
        WithLp.toLp 2 (x, (0 : F)) + WithLp.toLp 2 ((0 : E), y) := by
      simp [← WithLp.toLp_add]
    rw [split, map_add]
    rfl
  refine ⟨representation, ?_⟩
  intro x y
  have hn := congr_arg (fun v : ℝ => v ^ 2) (U.norm_map (WithLp.toLp 2 (x,y)))
  change ‖U (WithLp.toLp 2 (x, y))‖ ^ 2 = ‖WithLp.toLp 2 (x, y)‖ ^ 2 at hn
  rw [representation, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2] at hn
  exact hn

/-- Explicit unitary-feedback realization: the internal solution operator and
contractive external operator satisfy the block equations for the given `U`.
This holds for arbitrary dimension, with no finite matrix truncation. -/
theorem exists_transfer_of_isometry [CompleteSpace F]
    (U : WithLp 2 (E × F) →ₗᵢ[𝕜] WithLp 2 (E × F))
    (Z : F →L[𝕜] F) (hz : ‖Z‖ < 1) :
    ∃ (W : E →L[𝕜] E) (Y : E →L[𝕜] F), ‖W‖ ≤ 1 ∧
      (∀ x, U (WithLp.toLp 2 (x, Z (Y x))) = WithLp.toLp 2 (W x, Y x)) ∧
      (∀ x y, (U (WithLp.toLp 2 (x, Z y))).snd = y → y = Y x) := by
  obtain ⟨A, B, C, D, hu, h⟩ := isometry_has_blocks U
  obtain ⟨Y, hy, hyUnique, hw⟩ := h.exists_transfer Z hz
  refine ⟨A + B.comp (Z.comp Y), Y, hw, ?_, ?_⟩
  · intro x
    rw [hu, hy]
    rfl
  · intro x y hf
    apply hyUnique x y
    rw [hu] at hf
    exact hf

end Bidisc.Proof

#print axioms Bidisc.Proof.exists_transfer_of_isometry
