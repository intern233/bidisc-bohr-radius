import Lurking
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! The defect-space unitary for Andô's dilation theorem for commuting
contractions. The defect operators are constructed by continuous functional
calculus, not supplied as assumptions. -/

noncomputable section
namespace Bidisc.Proof
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The positive square root of `1 - T* T` reproduces the Hilbert-space
bilinear defect of every contraction. -/
theorem exists_defect_operator (T : E →L[ℂ] E) (ht : ‖T‖ ≤ 1) :
    ∃ D : E →L[ℂ] E, ∀ x y, ⟪D x,D y⟫_ℂ = ⟪x,y⟫_ℂ - ⟪T x,T y⟫_ℂ := by
  have hs : ‖star T * T‖ ≤ 1 := by
    rw [CStarRing.norm_star_mul_self]
    nlinarith [norm_nonneg T]
  have hp : 0 ≤ 1 - star T * T := sub_nonneg.mpr
    ((CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg T)).mp hs)
  let D := CFC.sqrt (1 - star T * T)
  have hd : star D = D := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
  have hDD : star D * D = 1 - star T * T := by
    rw [hd]
    exact CFC.sqrt_mul_sqrt_self _ hp
  refine ⟨D, fun x y => ?_⟩
  have hh := congrArg (fun M : E →L[ℂ] E => ⟪x, M y⟫_ℂ) hDD
  simpa only [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, sub_apply, one_apply_eq_self, inner_sub_right] using hh

abbrev PairHilbert (E : Type*) := WithLp 2 (E × E)

/-- The compatible four-fold defect space in Andô's construction. The order
of the second pair is chosen so the two successive shift colligations have
identical two-step action. -/
theorem ando_defect_unitary (S T : E →L[ℂ] E) (hs : ‖S‖ ≤ 1) (ht : ‖T‖ ≤ 1)
    (hst : Commute S T) :
    ∃ (D₁ D₂ : E →L[ℂ] E)
      (U : PairHilbert (PairHilbert E) ≃ₗᵢ[ℂ] PairHilbert (PairHilbert E)),
      (∀ x y, ⟪D₁ x,D₁ y⟫_ℂ = ⟪x,y⟫_ℂ - ⟪S x,S y⟫_ℂ) ∧
      (∀ x y, ⟪D₂ x,D₂ y⟫_ℂ = ⟪x,y⟫_ℂ - ⟪T x,T y⟫_ℂ) ∧
      ∀ x, U (WithLp.toLp 2 (WithLp.toLp 2 (D₁ (T x), D₂ x), (0 : PairHilbert E))) =
            WithLp.toLp 2 (WithLp.toLp 2 (D₂ (S x), D₁ x), 0) := by
  obtain ⟨D₁, h₁⟩ := exists_defect_operator S hs
  obtain ⟨D₂, h₂⟩ := exists_defect_operator T ht
  let a (x : E) : PairHilbert E := WithLp.toLp 2 (D₁ (T x), D₂ x)
  let b (x : E) : PairHilbert E := WithLp.toLp 2 (D₂ (S x), D₁ x)
  have comm (x : E) : S (T x) = T (S x) := DFunLike.congr_fun hst.eq x
  have gram (x y : E) : ⟪a x, a y⟫_ℂ = ⟪b x, b y⟫_ℂ := by
    simp [a,b,WithLp.prod_inner_apply,h₁,h₂,comm]
  obtain ⟨u, hu⟩ := lurking_on_closed_spans gram
  obtain ⟨U, hU⟩ := exists_unitary_extension _ _ u
  refine ⟨D₁, D₂, U, h₁, h₂, fun x => ?_⟩
  have ha : a x ∈ (Submodule.span ℂ (Set.range a)).topologicalClosure :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, rfl⟩)
  simpa [hu x ha, a, b] using hU ⟨a x, ha⟩

end Bidisc.Proof
#print axioms Bidisc.Proof.ando_defect_unitary
