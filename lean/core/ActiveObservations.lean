import ActivePlane
/-! The active projection acts on the two coordinate Hilbert spaces by the
rank-one projections along their selected unit features. -/
noncomputable section
namespace Bidisc.Agler
open ContinuousLinearMap
open scoped InnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem activeMap_adjoint (e : E) (f : F) (he : ‖e‖=1) (hf : ‖f‖=1)
    (x : SumSpace E F) :
    (activeMap e f he hf).toContinuousLinearMap.adjoint x =
      WithLp.toLp 2 (⟪e,x.fst⟫_ℂ,⟪f,x.snd⟫_ℂ) := by
  apply ext_inner_left ℂ
  intro a
  rw [adjoint_inner_right,WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  change ⟪a.fst • e,x.fst⟫_ℂ+⟪a.snd • f,x.snd⟫_ℂ =
    ⟪a.fst,⟪e,x.fst⟫_ℂ⟫_ℂ+⟪a.snd,⟪f,x.snd⟫_ℂ⟫_ℂ
  simp only [inner_smul_left,RCLike.inner_apply']

theorem exterior_observations (e : E) (f : F) (he : ‖e‖=1) (hf : ‖f‖=1)
    (x : SumSpace E F) :
    ‖x - activeProj (activeMap e f he hf) x‖^2 =
      ‖x.fst-⟪e,x.fst⟫_ℂ • e‖^2 + ‖x.snd-⟪f,x.snd⟫_ℂ • f‖^2 := by
  change ‖x - activeMap e f he hf ((activeMap e f he hf).toContinuousLinearMap.adjoint x)‖^2=_
  rw [activeMap_adjoint,WithLp.prod_norm_sq_eq_of_L2]
  rfl

end Bidisc.Agler
#print axioms Bidisc.Agler.exterior_observations
