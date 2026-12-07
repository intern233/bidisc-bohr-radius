import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.LinearCombination

/-! Gram-preserving data yield an onto isometry of the closed spans. This is
the lurking-isometry step in a Hilbert-space realization. -/

noncomputable section
namespace Bidisc.Proof
open scoped InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜] {ι E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Inner products of all linear combinations are determined by the Gram kernel. -/
theorem linearCombination_inner_eq_of_gram {a : ι → E} {b : ι → F}
    (h : ∀ i j, ⟪a i, a j⟫_𝕜 = ⟪b i, b j⟫_𝕜) (s t : ι →₀ 𝕜) :
    ⟪Finsupp.linearCombination 𝕜 a s, Finsupp.linearCombination 𝕜 a t⟫_𝕜 =
    ⟪Finsupp.linearCombination 𝕜 b s, Finsupp.linearCombination 𝕜 b t⟫_𝕜 := by
  simp_rw [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, h]

/-- Equal Gram kernels give an isometry of the two algebraic spans, expressed
as the ranges of their synthesis maps. -/
theorem lurking_on_ranges {a : ι → E} {b : ι → F}
    (h : ∀ i j, ⟪a i, a j⟫_𝕜 = ⟪b i, b j⟫_𝕜) :
    ∃ U : LinearMap.range (Finsupp.linearCombination 𝕜 a) ≃ₗᵢ[𝕜]
            LinearMap.range (Finsupp.linearCombination 𝕜 b),
      ∀ s, ↑(U ((Finsupp.linearCombination 𝕜 a).rangeRestrict s)) =
        Finsupp.linearCombination 𝕜 b s := by
  let A := Finsupp.linearCombination 𝕜 a
  let B := Finsupp.linearCombination 𝕜 b
  have hn (s : ι →₀ 𝕜) : ‖A s‖ = ‖B s‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜) (A s), norm_eq_sqrt_re_inner (𝕜 := 𝕜) (B s),
      linearCombination_inner_eq_of_gram h s s]
  have hk : LinearMap.ker A = LinearMap.ker B := by
    ext s
    simp only [LinearMap.mem_ker]
    rw [← norm_eq_zero, hn, norm_eq_zero]
  let e : LinearMap.range A ≃ₗ[𝕜] LinearMap.range B :=
    (A.quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ hk)).trans B.quotKerEquivRange
  have he (s : ι →₀ 𝕜) : ↑(e (A.rangeRestrict s)) = B s := by
    change (B.quotKerEquivRange ((Submodule.quotEquivOfEq _ _ hk)
      (A.quotKerEquivRange.symm ⟨A s, _⟩)) : F) = B s
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    exact (congrArg (fun q => (B.quotKerEquivRange q : F))
      (Submodule.quotEquivOfEq_mk _ _ hk s)).trans (B.quotKerEquivRange_apply_mk s)
  have preserve (x : LinearMap.range A) : ‖e x‖ = ‖x‖ := by
    rcases x with ⟨x, s, rfl⟩
    change ‖(e (A.rangeRestrict s) : F)‖ = ‖A s‖
    rw [he, hn]
  exact ⟨⟨e, preserve⟩, he⟩

/-- Inclusion of a linear subspace into its closure has dense range. -/
private theorem dense_inclusion_closure (P : Submodule 𝕜 E) :
    DenseRange (Submodule.inclusion P.le_topologicalClosure) :=
  (denseRange_inclusion_iff P.le_topologicalClosure).mpr (fun _ h => h)

/-- The lurking isometry maps the closed span onto the closed span and sends
every prescribed generator to its partner, with no independence required. -/
theorem lurking_on_closed_spans [CompleteSpace E] [CompleteSpace F]
    {a : ι → E} {b : ι → F}
    (h : ∀ i j, ⟪a i, a j⟫_𝕜 = ⟪b i, b j⟫_𝕜) :
    ∃ U : (Submodule.span 𝕜 (Set.range a)).topologicalClosure ≃ₗᵢ[𝕜]
          (Submodule.span 𝕜 (Set.range b)).topologicalClosure,
      ∀ i, ∀ ha : a i ∈ (Submodule.span 𝕜 (Set.range a)).topologicalClosure,
        ↑(U ⟨a i, ha⟩) = b i := by
  classical
  rw [← Finsupp.range_linearCombination, ← Finsupp.range_linearCombination]
  let A := Finsupp.linearCombination 𝕜 a
  let B := Finsupp.linearCombination 𝕜 b
  obtain ⟨u, hu⟩ := lurking_on_ranges h
  let ia := Submodule.inclusion (LinearMap.range A).le_topologicalClosure
  let ib := Submodule.inclusion (LinearMap.range B).le_topologicalClosure
  have hdA : DenseRange ia := dense_inclusion_closure _
  have hdB : DenseRange ib := dense_inclusion_closure _
  have hn (x : LinearMap.range A) : ‖ib (u x)‖ = ‖ia x‖ := u.norm_map x
  let e := u.toLinearEquiv.extendOfIsometry ia ib hdA hdB hn
  refine ⟨e, ?_⟩
  intro i hi
  let s := Finsupp.single i (1 : 𝕜)
  have ha : A s = a i := by simp [A,s]
  have hb : B s = b i := by simp [B,s]
  have hx : (⟨a i, hi⟩ : (LinearMap.range A).topologicalClosure) =
      ia (A.rangeRestrict s) := Subtype.ext ha.symm
  rw [hx, LinearEquiv.extendOfIsometry_eq]
  exact (hu s).trans hb

/-- The normalized Herglotz kernel factors through a difference of Gram kernels.
Evaluating the identity on the four corners `(i,j)`, `(i,o)`, `(o,j)` and
`(o,o)` produces an exact equality of the two Gram kernels used in the
lurking-isometry construction. Mathlib's inner product is linear on the right. -/
theorem gram_of_herglotz_kernel (o : ι) (g a : ι → E) (H : ι → 𝕜)
    (hzero : a o = 0)
    (hk : ∀ i j, 2 * (⟪g i, g j⟫_𝕜 - ⟪a i, a j⟫_𝕜) = star (H i) + H j) :
    ∀ i j, ⟪a i, a j⟫_𝕜 = ⟪g i - g o, g j - g o⟫_𝕜 := by
  intro i j
  have hij := hk i j
  have hio := hk i o
  have hoj := hk o j
  have hoo := hk o o
  simp only [hzero, inner_zero_right, inner_zero_left, sub_zero] at hio hoj hoo
  simp only [inner_sub_left, inner_sub_right]
  linear_combination (-1 / 2 : 𝕜) * hij + (1 / 2 : 𝕜) * hio +
    (1 / 2 : 𝕜) * hoj - (1 / 2 : 𝕜) * hoo

/-- From the Herglotz decomposition, normalized at `o`, obtain a surjective
isometry between the two closed spans sending `a i` to `g i - g o`.
In the bidisc realization `a i = Z i (g i)`. -/
theorem lurking_from_herglotz_kernel [CompleteSpace E] (o : ι)
    (g a : ι → E) (H : ι → 𝕜) (hzero : a o = 0)
    (hk : ∀ i j, 2 * (⟪g i, g j⟫_𝕜 - ⟪a i, a j⟫_𝕜) = star (H i) + H j) :
    ∃ U : (Submodule.span 𝕜 (Set.range a)).topologicalClosure ≃ₗᵢ[𝕜]
          (Submodule.span 𝕜 (Set.range (fun i => g i - g o))).topologicalClosure,
      ∀ i, ∀ ha : a i ∈ (Submodule.span 𝕜 (Set.range a)).topologicalClosure,
        ↑(U ⟨a i, ha⟩) = g i - g o :=
  lurking_on_closed_spans (gram_of_herglotz_kernel o g a H hzero hk)

/-- The four orthogonal summands are rearranged when enlarging a partial
isometry to a surjective isometry on a doubled Hilbert space. -/
private def rearrange (P Q : Submodule 𝕜 E) (u : P ≃ₗᵢ[𝕜] Q) :
    WithLp 2 (WithLp 2 (P × Pᗮ) × WithLp 2 (Q × Qᗮ)) ≃ₗᵢ[𝕜]
    WithLp 2 (WithLp 2 (Q × Qᗮ) × WithLp 2 (P × Pᗮ)) where
  toFun x := WithLp.toLp 2 (WithLp.toLp 2 (u x.fst.fst, x.snd.snd),
                            WithLp.toLp 2 (u.symm x.snd.fst, x.fst.snd))
  invFun y := WithLp.toLp 2 (WithLp.toLp 2 (u.symm y.fst.fst, y.snd.snd),
                             WithLp.toLp 2 (u y.snd.fst, y.fst.snd))
  left_inv x := by simp; rfl
  right_inv x := by simp; rfl
  map_add' x y := by simp; rfl
  map_smul' r x := by simp; rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [WithLp.prod_norm_sq_eq_of_L2]
    change ‖u x.fst.fst‖ ^ 2 + ‖x.snd.snd‖ ^ 2 +
      (‖u.symm x.snd.fst‖ ^ 2 + ‖x.fst.snd‖ ^ 2) = _
    rw [u.norm_map, u.symm.norm_map]
    ring

/-- Every partial isometry of a Hilbert space extends on its original copy
to a surjective linear isometry on `E ⊕₂ E`, with no codimension hypothesis. -/
theorem exists_unitary_extension [CompleteSpace E] (P Q : Submodule 𝕜 E)
    [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection] (u : P ≃ₗᵢ[𝕜] Q) :
    ∃ U : WithLp 2 (E × E) ≃ₗᵢ[𝕜] WithLp 2 (E × E),
      ∀ x : P, U (WithLp.toLp 2 ((x : E), (0 : E))) = WithLp.toLp 2 ((u x : E), 0) := by
  let d := P.orthogonalDecomposition.withLpProdCongr 2 Q.orthogonalDecomposition
  let c := Q.orthogonalDecomposition.withLpProdCongr 2 P.orthogonalDecomposition
  refine ⟨(d.trans (rearrange P Q u)).trans c.symm, ?_⟩
  intro x
  apply c.injective
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  simp [c, d, rearrange, Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero x.property,
    Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero (u x).property]

/-- Hilbert-space realization of normalized positive-real Gram data. The
result includes the norm-one distinguished state, the scalar Herglotz matrix
element, and a genuine unitary on one fixed enlarged space for every `i`. -/
theorem unitary_from_herglotz_kernel [CompleteSpace E] (o : ι)
    (g a : ι → E) (H : ι → 𝕜) (hzero : a o = 0) (hH : H o = 1)
    (hk : ∀ i j, 2 * (⟪g i, g j⟫_𝕜 - ⟪a i, a j⟫_𝕜) = star (H i) + H j) :
    ‖g o‖ = 1 ∧ (∀ i, H i + 1 = 2 * ⟪g o, g i⟫_𝕜) ∧
    ∃ U : WithLp 2 (E × E) ≃ₗᵢ[𝕜] WithLp 2 (E × E),
      ∀ i, U (WithLp.toLp 2 (a i, (0 : E))) = WithLp.toLp 2 (g i - g o, 0) := by
  have eval (i : ι) := hk o i
  simp only [hzero, hH, star_one, inner_zero_left, sub_zero] at eval
  have hnorm : ⟪g o, g o⟫_𝕜 = 1 := by
    have h := eval o
    rw [hH] at h
    linear_combination (1 / 2 : 𝕜) * h
  refine ⟨?_, fun i => (add_comm _ _).trans (eval i).symm, ?_⟩
  · rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜), hnorm]
    simp
  · obtain ⟨u, hu⟩ := lurking_from_herglotz_kernel o g a H hzero hk
    obtain ⟨U, hU⟩ := exists_unitary_extension _ _ u
    refine ⟨U, fun i => ?_⟩
    have ha : a i ∈ (Submodule.span 𝕜 (Set.range a)).topologicalClosure :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
    have h := hU ⟨a i, ha⟩
    simpa [hu i ha] using h

end Bidisc.Proof
#print axioms Bidisc.Proof.lurking_on_closed_spans

#print axioms Bidisc.Proof.lurking_from_herglotz_kernel

#print axioms Bidisc.Proof.exists_unitary_extension

#print axioms Bidisc.Proof.unitary_from_herglotz_kernel
