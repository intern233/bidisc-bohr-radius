import C59a
import Mathlib.Analysis.InnerProductSpace.Positive

noncomputable section
namespace Bohr135.Bootstrap
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Aligning the right and left singular frames yields the sharp polar
approximation estimate in any finite number of dimensions. -/
theorem canonical_polar_bound (T : E →L[ℂ] E) (b c : OrthonormalBasis ι ℂ E)
    (σ : ι → ℝ) (hT : ∀ i, T (b i) = (σ i:ℂ) • c i)
    {t : ℝ} (ht : 0≤t) (hl : ∀ i, 1-t≤σ i) (hu : ∀ i, σ i≤1) :
    ‖T-(b.equiv c (Equiv.refl ι)).toContinuousLinearEquiv.toContinuousLinearMap‖≤t := by
  let U := b.equiv c (Equiv.refl ι)
  let D := T-U.toContinuousLinearEquiv.toContinuousLinearMap
  apply D.opNorm_le_bound ht
  intro x
  have hact (i : ι) : D (b i) = ((σ i:ℂ)-1) • c i := by
    simp [D,U,hT,sub_smul]
  have hrepr : D x = ∑ j, ((b.repr x j)*((σ j:ℂ)-1)) • c j := by
    calc
      D x = D (∑ j, (b.repr x j) • b j) := by rw [b.sum_repr]
      _ = _ := by simp only [map_sum,map_smul,hact,smul_smul]
  have coord (i : ι) : ⟪c i,D x⟫_ℂ = (b.repr x i)*((σ i:ℂ)-1) := by
    rw [hrepr,inner_sum]
    simp [inner_smul_right,orthonormal_iff_ite.mp c.orthonormal]
  have hcoeff (i : ι) : ‖(σ i:ℂ)-1‖≤t := by
    rw [show (σ i:ℂ)-1=((σ i-1:ℝ):ℂ) by push_cast; ring,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (hu i))]
    linarith only [hl i]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ht (norm_nonneg _))).mp
  rw [← c.sum_sq_norm_inner_right (D x),mul_pow,← b.sum_sq_norm_inner_right x,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [coord,norm_mul,mul_pow,OrthonormalBasis.repr_apply_apply,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hcoeff i) _) (sq_nonneg _)

theorem polar_from_singular_frames (T : E →L[ℂ] E) (b c : OrthonormalBasis ι ℂ E)
    (σ : ι → ℝ) (hT : ∀ i, T (b i) = (σ i:ℂ) • c i)
    {t : ℝ} (ht : 0≤t) (hl : ∀ i, 1-t≤σ i) (hu : ∀ i, σ i≤1) :
    ∃ U : E ≃ₗᵢ[ℂ] E, ‖T-U.toContinuousLinearEquiv.toContinuousLinearMap‖≤t :=
  ⟨b.equiv c (Equiv.refl ι),canonical_polar_bound T b c σ hT ht hl hu⟩

#print axioms polar_from_singular_frames
end Bohr135.Bootstrap
