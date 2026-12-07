import ActiveResolvent
import OrthogonalBlocks
import SchurElimination
import FeedbackAnalytic

/-! An analytic two-dimensional transfer matrix for the same unitary and
state that appear in the coefficient Gram inequalities, in the original UZ order. -/
noncomputable section
namespace Bidisc.Agler
open ContinuousLinearMap
open scoped InnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem exteriorPencil_analytic (J : Plane →ₗᵢ[ℂ] SumSpace E F)
    (h : ∀ z w : ℂ, ∀ x : Plane, pencil z w (J x) = J (pencil z w x))
    (p : ℂ × ℂ) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => exteriorPencil J h q.1 q.2) p := by
  have lin (z w : ℂ) : exteriorPencil J h z w =
      z • exteriorPencil J h 1 0 + w • exteriorPencil J h 0 1 := by
    ext1 x
    apply Subtype.ext
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · change z • x.val.fst = z • ((1:ℂ) • x.val.fst) + w • ((0:ℂ) • x.val.fst)
      simp
    · change w • x.val.snd = z • ((0:ℂ) • x.val.snd) + w • ((1:ℂ) • x.val.snd)
      simp
  simp_rw [funext (fun q : ℂ × ℂ => lin q.1 q.2)]
  exact (analyticAt_fst.smul analyticAt_const).add (analyticAt_snd.smul analyticAt_const)

theorem activeDecomp_first (J : Plane →ₗᵢ[ℂ] SumSpace E F) (x : SumSpace E F) :
    ((activeDecomp J) x).fst = J.toContinuousLinearMap.adjoint x := by
  let y := activeDecomp J x
  have he : J y.fst + y.snd.val = x := (activeDecomp_symm J y.fst y.snd).symm.trans
    ((activeDecomp J).symm_apply_apply x)
  have hz : J.toContinuousLinearMap.adjoint y.snd.val = 0 := by
    apply ext_inner_left ℂ
    intro a
    rw [adjoint_inner_right,inner_zero_right]
    exact ((ActiveRange J).mem_orthogonal _).1 y.snd.property _ (LinearMap.mem_range_self _ _)
  show y.fst = J.toContinuousLinearMap.adjoint x
  conv_rhs => rw [← he,map_add,hz,add_zero]
  exact (DFunLike.congr_fun J.adjoint_comp_self y.fst).symm

private def splitUnitary (W : SumSpace E F ≃ₗᵢ[ℂ] SumSpace E F)
    (J : Plane →ₗᵢ[ℂ] SumSpace E F) :=
  ((activeDecomp J).symm.trans W).trans (activeDecomp J)

theorem analytic_active_transfer (U : SumSpace E F ≃ₗᵢ[ℂ] SumSpace E F)
    (J : Plane →ₗᵢ[ℂ] SumSpace E F)
    (hJ : ∀ z w : ℂ, ∀ x : Plane, pencil z w (J x) = J (pencil z w x)) :
    ∃ W : ℂ × ℂ → (Plane →L[ℂ] Plane),
      W 0 = compression U J ∧ ∀ p : ℂ × ℂ, ‖p.1‖ < 1 → ‖p.2‖ < 1 →
      AnalyticAt ℂ W p ∧ ‖W p‖ ≤ 1 ∧
      ∀ (M : (SumSpace E F →L[ℂ] SumSpace E F)ˣ),
        (M : SumSpace E F →L[ℂ] SumSpace E F) =
          1 - U.toContinuousLinearEquiv.toContinuousLinearMap * pencil p.1 p.2 →
        ∃ V : (Plane →L[ℂ] Plane)ˣ,
          (V : Plane →L[ℂ] Plane) = 1-W p*pencil p.1 p.2 ∧
          ∀ a b : Plane, ⟪J a,(↑M⁻¹ : SumSpace E F →L[ℂ] SumSpace E F) (J b)⟫_ℂ
            = ⟪a,(↑V⁻¹ : Plane →L[ℂ] Plane) b⟫_ℂ := by
  let T := splitUnitary U J
  obtain ⟨A,B,C,D,hU,hi⟩ := Bidisc.Proof.isometry_has_blocks T.toLinearIsometry
  let W := fun p : ℂ × ℂ => Bidisc.Proof.feedback A B C D (exteriorPencil J hJ p.1 p.2)
  have hh (x : Plane) : (activeDecomp J).symm (WithLp.toLp 2 (x,0)) = J x := by
    rw [activeDecomp_symm]; exact add_zero _
  have hA : A = compression U J := by
    ext1 a
    have eq := congrArg WithLp.fst (hU a 0)
    change ((activeDecomp J) (U ((activeDecomp J).symm (WithLp.toLp 2 (a,0))))).fst =
      A a+B 0 at eq
    rw [hh,activeDecomp_first,map_zero,add_zero] at eq
    exact eq.symm
  refine ⟨W,?_,?_⟩
  · have zero : exteriorPencil J hJ 0 0 = 0 := by
      apply norm_le_zero_iff.mp
      simpa using exteriorPencil_norm J hJ 0 0
    change Bidisc.Proof.feedback A B C D (exteriorPencil J hJ 0 0) = _
    rw [zero,Bidisc.Proof.feedback_zero,hA]
  intro p hz hw
  let Z : Plane →L[ℂ] Plane := pencil p.1 p.2
  let S := exteriorPencil J hJ p.1 p.2
  have hs : ‖S‖<1 := (exteriorPencil_norm J hJ _ _).trans_lt (max_lt hz hw)
  have hz' : ‖Z‖<1 := (pencil_norm _ _).trans_lt (max_lt hz hw)
  refine ⟨(Bidisc.Proof.feedback_analyticAt A B C D S hi.norm_state_le_one hs).comp (f:=fun q : ℂ × ℂ => exteriorPencil J hJ q.1 q.2)
    (exteriorPencil_analytic J hJ p),Bidisc.Proof.feedback_contractive A B C D S hi hs,?_⟩
  intro M hm
  let ZS := block Z S
  let L := T.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ‖L‖≤1 := L.opNorm_le_bound zero_le_one (by intro x; simp [L])
  have nb : ‖ZS‖ < 1 := (block_norm Z S (le_max_of_le_left (norm_nonneg _))
    (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt hz' hs)
  let N := Units.oneSub (L*ZS) ((norm_mul_le L ZS).trans_lt
    ((mul_le_of_le_one_left (norm_nonneg ZS) hL).trans_lt nb))
  have hN : (N : SumSpace Plane (Exterior J) →L[ℂ] SumSpace Plane (Exterior J))=1-L*ZS :=
    Units.val_oneSub _ _
  obtain ⟨W',Y,V,_,hv,hu,_,coeff⟩ := schur_eliminate_original T Z S hz' hs N hN
  have key (x : Plane) := (hU x (S (Y x))).symm.trans (hu x)
  have ident : W'=W p := Bidisc.Proof.feedback_identified A B C D S hi hs W' Y
    (fun x => congrArg WithLp.fst (key x)) (fun x => congrArg WithLp.snd (key x))
  refine ⟨V,hv.trans (by rw [ident]),?_⟩
  have intertwine (x : SumSpace Plane (Exterior J)) :
      (M : SumSpace E F →L[ℂ] SumSpace E F) ((activeDecomp J).symm x) =
        (activeDecomp J).symm ((N : SumSpace Plane (Exterior J) →L[ℂ] SumSpace Plane (Exterior J)) x) := by
    rw [hm,hN]
    change (activeDecomp J).symm x - U (pencil p.1 p.2 ((activeDecomp J).symm x)) =
      (activeDecomp J).symm (x - (activeDecomp J) (U ((activeDecomp J).symm (ZS x))))
    rw [map_sub,LinearIsometryEquiv.symm_apply_apply,diagonal_decomposition J hJ]
  intro a b
  let k := WithLp.toLp 2 (b,(0 : Exterior J))
  let u := (↑N⁻¹ : SumSpace Plane (Exterior J) →L[ℂ] SumSpace Plane (Exterior J)) k
  have nu : (N : SumSpace Plane (Exterior J) →L[ℂ] SumSpace Plane (Exterior J)) u = k := by
    change (N : SumSpace Plane (Exterior J) →L[ℂ] SumSpace Plane (Exterior J)) ((↑N⁻¹ : SumSpace Plane (Exterior J) →L[ℂ] SumSpace Plane (Exterior J)) k)=k
    rw [← mul_apply_eq_comp,Units.mul_inv,one_apply_eq_self]
  have he := intertwine u
  rw [nu,hh] at he
  have solved : (↑M⁻¹ : SumSpace E F →L[ℂ] SumSpace E F) (J b) = (activeDecomp J).symm u := by
    rw [← he,← mul_apply_eq_comp,Units.inv_mul,one_apply_eq_self]
  rw [solved,← hh a,(activeDecomp J).symm.inner_map_map]
  exact coeff a b

end Bidisc.Agler
#print axioms Bidisc.Agler.analytic_active_transfer
