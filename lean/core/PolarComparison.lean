import LeftTransfer

noncomputable section
namespace Bidisc.Agler
open ContinuousLinearMap
open scoped InnerProductSpace ComplexOrder

/-- Page-eight polar difference, retaining a single analytic positive-real
factor F throughout the bidisc, and the exact trace of its base mass. -/
def PolarComparison (H : ℂ × ℂ → ℂ) (a : Plane) (Q : PlaneEndˣ)
    (P : PlaneEnd) (t : ℝ) (F : ℂ × ℂ → PlaneEnd) : Prop :=
  F 0=(1/2:ℝ) • (1-P) ∧ 2*(LinearMap.trace ℂ Plane (F 0).toLinearMap).re=t ∧
  ∀ p : DiscData, AnalyticAt ℂ F p.val ∧ 0≤F p.val+star (F p.val) ∧
    ∃ R : PlaneEndˣ, (R:PlaneEnd)=1-discPencil p.val*(Q:PlaneEnd) ∧
      (⟪a,(↑R⁻¹:PlaneEnd) a⟫_ℂ-1) - (H p-1)/2 =
        2*⟪a,((↑R⁻¹:PlaneEnd)*discPencil p.val*F p.val*(Q:PlaneEnd)*(↑R⁻¹:PlaneEnd)) a⟫_ℂ

theorem polar_comparison_of_left {H : ℂ × ℂ → ℂ} {a : Plane} {W : ℂ × ℂ → PlaneEnd}
    (h : LeftPlaneModel H a W) (Q : PlaneEndˣ) (P : PlaneEnd)
    (hz : W 0=P*(Q:PlaneEnd)) (hq : ‖(Q:PlaneEnd)‖≤1) (hi : ‖(↑Q⁻¹:PlaneEnd)‖≤1) :
    PolarComparison H a Q P (LinearMap.trace ℂ Plane (1-P).toLinearMap).re (comparisonF Q W) := by
  let F := comparisonF Q W
  have fz : F 0=(1/2:ℝ) • (1-P) := comparison_F_zero Q W P hz
  have hsum : F 0+F 0=1-P := by
    rw [← two_smul ℝ (F 0),fz,smul_smul]; norm_num
  have ht := congrArg (fun A : PlaneEnd => (LinearMap.trace ℂ Plane A.toLinearMap).re) hsum
  change (LinearMap.trace ℂ Plane ((F 0).toLinearMap+(F 0).toLinearMap)).re=_ at ht
  rw [map_add,Complex.add_re] at ht
  refine ⟨fz,by change 2*(LinearMap.trace ℂ Plane (F 0).toLinearMap).re=_;linarith only [ht],?_⟩
  intro p
  obtain ⟨hol,hW,V,hV,hcoef⟩ := h p
  obtain ⟨af,pos,R,hR,op⟩ := left_transfer_at Q W p hq hi hol hW V hV
  refine ⟨af,pos,R,hR,?_⟩
  have hg : comparisonG Q W p.val=F p.val+F p.val :=
    (two_smul_F Q W p.val).symm.trans (two_smul ℝ (F p.val))
  rw [hg,mul_add,add_mul,add_mul] at op
  let B := (↑R⁻¹:PlaneEnd)*discPencil p.val*F p.val*(Q:PlaneEnd)*(↑R⁻¹:PlaneEnd)
  have e := congrArg (fun y : Plane => ⟪a,y⟫_ℂ) (DFunLike.congr_fun op a)
  change ⟪a,(↑R⁻¹:PlaneEnd) a-(↑V⁻¹:PlaneEnd) a⟫_ℂ = ⟪a,B a+B a⟫_ℂ at e
  rw [inner_sub_right,inner_add_right] at e
  change (⟪a,(↑R⁻¹:PlaneEnd) a⟫_ℂ-1) - (H p-1)/2=2*⟪a,B a⟫_ℂ
  linear_combination e-hcoef/2

/-- Convert the original UZ model with its true right polar factor into
the paper's ZQ comparison with a positive left polar factor and unchanged
trace loss. -/
theorem polar_comparison_of_model {H : ℂ × ℂ → ℂ} {a : Plane} {W : ℂ × ℂ → PlaneEnd}
    (h : PlaneModel H a W) (U : Plane ≃ₗᵢ[ℂ] Plane) (P : PlaneEnd)
    (hp : P.IsPositive) (polar : W 0=U.toContinuousLinearEquiv.toContinuousLinearMap*P) :
    let Q := transposeUnit (operatorUnit U)
    (planeTranspose P).IsPositive ∧
    ∃ F : ℂ × ℂ → PlaneEnd, PolarComparison H (conjugatePlane a) Q (planeTranspose P)
      (LinearMap.trace ℂ Plane (1-P).toLinearMap).re F := by
  obtain ⟨rot,positive,tr,hQ,hi,_⟩ := transpose_polar (W 0) P U polar hp
  dsimp only
  refine ⟨positive,comparisonF (transposeUnit (operatorUnit U)) (fun p => planeTranspose (W p)),?_⟩
  rw [← tr]
  exact polar_comparison_of_left (transpose_plane_model h) _ _ rot hQ hi

end Bidisc.Agler
#print axioms Bidisc.Agler.polar_comparison_of_model
