import Transfer
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Analytic.Constructions
/-! The Schur transfer operator as an actual analytic function of its
exterior feedback, including its value at zero and its contraction bound. -/
noncomputable section
namespace Bidisc.Proof
open ContinuousLinearMap
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def feedback (A : E →L[ℂ] E) (B : F →L[ℂ] E) (C : E →L[ℂ] F) (D S : F →L[ℂ] F) :
    E →L[ℂ] E := A + B.comp ((S*Ring.inverse (1-D*S)).comp C)

theorem feedback_zero (A : E →L[ℂ] E) (B : F →L[ℂ] E) (C : E →L[ℂ] F) (D : F →L[ℂ] F) :
    feedback A B C D 0 = A := by simp [feedback]

theorem feedback_contractive (A : E →L[ℂ] E) (B : F →L[ℂ] E) (C : E →L[ℂ] F)
    (D S : F →L[ℂ] F) (h : IsometricBlocks A B C D) (hs : ‖S‖ < 1) :
    ‖feedback A B C D S‖ ≤ 1 := by
  have hDS := (norm_mul_le D S).trans_lt
    ((mul_le_of_le_one_left (norm_nonneg S) h.norm_state_le_one).trans_lt hs)
  let M := Units.oneSub (D*S) hDS
  have hM : (M : F →L[ℂ] F) = 1-D*S := Units.val_oneSub _ _
  let Y := (↑M⁻¹ : F →L[ℂ] F).comp C
  have hy (x : E) : C x + D (S (Y x)) = Y x := by
    have eq := DFunLike.congr_fun M.val_inv (C x)
    rw [hM] at eq
    change Y x-D (S (Y x)) = C x at eq
    rw [← eq]; abel
  apply (feedback A B C D S).opNorm_le_bound zero_le_one
  intro x
  simp only [feedback,← hM,Ring.inverse_unit,add_apply,comp_apply]
  simpa only [one_mul,Y,comp_apply,mul_apply_eq_comp] using h.feedback_norm_le S hs.le x (Y x) (hy x)

/-- Any linear operators satisfying the unitary block equations give the
same transfer function. This identifies the operator in Schur elimination
with the explicit analytic expression. -/
theorem feedback_identified (A : E →L[ℂ] E) (B : F →L[ℂ] E) (C : E →L[ℂ] F)
    (D S : F →L[ℂ] F) (h : IsometricBlocks A B C D) (hs : ‖S‖<1)
    (W : E →L[ℂ] E) (Y : E →L[ℂ] F)
    (hW : ∀ x, A x + B (S (Y x)) = W x) (hY : ∀ x, C x + D (S (Y x))=Y x) :
    W = feedback A B C D S := by
  have hDS := (norm_mul_le D S).trans_lt
    ((mul_le_of_le_one_left (norm_nonneg S) h.norm_state_le_one).trans_lt hs)
  let M := Units.oneSub (D*S) hDS
  have hM : (M : F →L[ℂ] F)=1-D*S := Units.val_oneSub _ _
  ext1 x
  have he : (M : F →L[ℂ] F) (Y x)=C x := by
    rw [hM]; change Y x - D (S (Y x))=C x
    exact sub_eq_iff_eq_add.mpr (hY x).symm
  have inv : (↑M⁻¹ : F →L[ℂ] F) (C x)=Y x := by
    rw [← he,← mul_apply_eq_comp,Units.inv_mul,one_apply_eq_self]
  simp only [feedback,← hM,Ring.inverse_unit,add_apply,comp_apply]
  change W x = A x+B (S ((↑M⁻¹ : F →L[ℂ] F) (C x)))
  rw [inv,hW]

theorem feedback_analyticAt (A : E →L[ℂ] E) (B : F →L[ℂ] E) (C : E →L[ℂ] F)
    (D S : F →L[ℂ] F) (hD : ‖D‖ ≤ 1) (hs : ‖S‖ < 1) :
    AnalyticAt ℂ (feedback A B C D) S := by
  have hDS := (norm_mul_le D S).trans_lt
    ((mul_le_of_le_one_left (norm_nonneg S) hD).trans_lt hs)
  let M := Units.oneSub (D*S) hDS
  have hM : (M : F →L[ℂ] F)=1-D*S := Units.val_oneSub _ _
  have ai : AnalyticAt ℂ Ring.inverse (1-D*S) := hM ▸ analyticAt_inverse (𝕜:=ℂ) M
  have lin : AnalyticAt ℂ (fun X : F →L[ℂ] F => 1-D*X) S :=
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  have hF : AnalyticAt ℂ (fun X : F →L[ℂ] F => X*Ring.inverse (1-D*X)) S :=
    analyticAt_id.mul (ai.comp (f:=fun X : F →L[ℂ] F => 1-D*X) lin)
  let before := (compL ℂ E F F).flip C
  let after := (compL ℂ E F E) B
  exact analyticAt_const.add ((after.analyticAt _).comp ((before.analyticAt _).comp hF))

end Bidisc.Proof
#print axioms Bidisc.Proof.feedback_analyticAt
#print axioms Bidisc.Proof.feedback_contractive
