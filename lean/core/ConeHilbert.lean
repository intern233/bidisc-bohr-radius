import FiniteCone
noncomputable section
open Set Filter
open scoped Topology ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Bidisc.FiniteAgler
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- The canonical finite-dimensional Hermitian form extending the separator's
    rank-one quadratic form. The first variable is conjugate-linear. -/
private def cross (x y : ι → ℂ) : Mat ι := Matrix.vecMulVec y (star x)
private def pol (L : Mat ι →L[ℝ] ℝ) (x y : ι → ℂ) : ℂ :=
  let F := StrongDual.extendRCLike (𝕜 := ℂ) L
  (F (cross x y) + conj (F (cross y x))) / 2

private theorem pol_diag (L : Mat ι →L[ℝ] ℝ) (x : ι → ℂ) :
    pol L x x = (L (rankOne x) : ℂ) := by
  change (_ + conj _) / 2 = _
  rw [Complex.add_conj]
  have he := StrongDual.re_extendRCLike_apply (𝕜 := ℂ) L (cross x x)
  change (StrongDual.extendRCLike L (cross x x) : ℂ).re = _ at he
  rw [he,Complex.ofReal_mul]; change (2:ℂ) * (L (rankOne x):ℂ) / 2 = _; ring

private theorem pol_symm (L : Mat ι →L[ℝ] ℝ) (x y : ι → ℂ) : conj (pol L y x) = pol L x y := by
  simp [pol,map_div,map_add,add_comm,show conj (2:ℂ) = 2 by exact map_ofNat (starRingEnd ℂ) 2]

private theorem pol_add (L : Mat ι →L[ℝ] ℝ) (x y v : ι → ℂ) :
    pol L (x+y) v = pol L x v + pol L y v := by
  simp only [pol,cross,star_add,Matrix.add_vecMulVec,Matrix.vecMulVec_add,map_add]; ring

private theorem pol_smul (L : Mat ι →L[ℝ] ℝ) (x y : ι → ℂ) (r : ℂ) :
    pol L (r • x) y = conj r * pol L x y := by
  simp only [pol,cross,star_smul,Matrix.smul_vecMulVec,Matrix.vecMulVec_smul,map_smul,
    smul_eq_mul,Complex.star_def,map_mul]; ring

private def perturb (x y : ι → ℂ) : ℂ := ∑ i, conj (x i) * y i
private def mass (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖^2

private theorem perturb_diag (x : ι → ℂ) : perturb x x = (mass x : ℂ) := by
  simp only [perturb,mass,Complex.ofReal_sum]; apply Finset.sum_congr rfl; intro i _
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

private theorem mass_pos (x : ι → ℂ) (hx : x ≠ 0) : 0 < mass x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

private theorem mass_mul {z : ι → ℂ} (hz : ∀ i, ‖z i‖ < 1) (v : ι → ℂ) : mass (z*v) ≤ mass v := by
  apply Finset.sum_le_sum; intro i _
  change ‖z i * v i‖^2 ≤ ‖v i‖^2
  rw [norm_mul,mul_pow]
  apply mul_le_of_le_one_left (sq_nonneg _)
  nlinarith [hz i,norm_nonneg (z i)]

/-- A strictly positive perturbation turns the separating quadratic form
    into a genuine finite-dimensional Hilbert structure on nodal vectors. -/
def separatorCore (L : Mat ι →L[ℝ] ℝ) (hL : ∀ x, 0 ≤ L (rankOne x))
    (e : ℝ) (he : 0 < e) : InnerProductSpace.Core ℂ (ι → ℂ) where
  inner x y := pol L x y + (e:ℂ)*perturb x y
  conj_inner_symm x y := by
    change conj (_ + _ * _) = _
    simp only [map_add,map_mul,pol_symm,Complex.conj_ofReal,perturb,map_sum,Complex.conj_conj]
    simp only [mul_comm]
  re_inner_nonneg x := by
    change 0 ≤ (pol L x x + (e:ℂ)*perturb x x).re
    rw [pol_diag,perturb_diag,← Complex.ofReal_mul,← Complex.ofReal_add,Complex.ofReal_re]
    exact add_nonneg (hL _) (mul_nonneg he.le (Finset.sum_nonneg (fun i _ => sq_nonneg _)))
  add_left x y z := by
    change pol L (x+y) z + (e:ℂ)*perturb (x+y) z = _
    simp only [pol_add,perturb,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]; ring
  smul_left x y r := by
    change pol L (r • x) y + (e:ℂ)*perturb (r • x) y = _
    simp only [pol_smul,perturb,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,← Finset.mul_sum]; ring
  definite x hx := by
    change pol L x x + (e:ℂ)*perturb x x = 0 at hx
    rw [pol_diag,perturb_diag,← Complex.ofReal_mul,← Complex.ofReal_add,Complex.ofReal_eq_zero] at hx
    by_contra hne
    linarith [hL x,mul_pos he (mass_pos x hne)]

private theorem separatorCore_diag (L : Mat ι →L[ℝ] ℝ) (hL : ∀ x, 0 ≤ L (rankOne x))
    (e : ℝ) (he : 0 < e) (v : ι → ℂ) :
    ((separatorCore L hL e he).inner v v).re = L (rankOne v) + e * mass v := by
  change (pol L v v + (e:ℂ)*perturb v v).re = _
  rw [pol_diag,perturb_diag,← Complex.ofReal_mul,← Complex.ofReal_add,Complex.ofReal_re]

/-- A failed Pick matrix yields a positive definite complex inner product on the finite
    nodal vectors, with contractive coordinate multipliers and expansivity at `1`. -/
theorem hilbert_counterexample {z w f : ι → ℂ} (hz : ∀ i, ‖z i‖ < 1) (hw : ∀ i, ‖w i‖ < 1)
    (hf : (rankOne 1 - rankOne f) ∉ cone z w) :
    ∃ C : InnerProductSpace.Core ℂ (ι → ℂ), (C.inner 1 1).re < (C.inner f f).re ∧
      ∀ v : ι → ℂ, (C.inner (z*v) (z*v)).re ≤ (C.inner v v).re ∧
        (C.inner (w*v) (w*v)).re ≤ (C.inner v v).re := by
  obtain ⟨L, hgap, hc⟩ := quadratic_counterexample hz hw hf
  let d := L (rankOne f) - L (rankOne (1 : ι → ℂ))
  let m := mass (1 : ι → ℂ) - mass f
  let e := d/(1+|m|)
  have hd : 0 < d := sub_pos.mpr hgap
  have hm : 0 < 1+|m| := by positivity
  have he : 0 < e := div_pos hd hm
  have heq : e * (1+|m|) = d := div_mul_cancel₀ _ hm.ne'
  have hem : e*m < d := by
    rw [← heq]
    apply mul_lt_mul_of_pos_left _ he
    linarith [le_abs_self m]
  refine ⟨separatorCore L (fun v => (hc v).1) e he,?_,fun v => ?_⟩
  · simp only [separatorCore_diag]
    dsimp [m,d] at hem
    linarith only [hem]
  · simp only [separatorCore_diag]
    exact ⟨add_le_add (hc v).2.1 (mul_le_mul_of_nonneg_left (mass_mul hz v) he.le),
      add_le_add (hc v).2.2 (mul_le_mul_of_nonneg_left (mass_mul hw v) he.le)⟩

#print axioms hilbert_counterexample

end Bidisc.FiniteAgler
