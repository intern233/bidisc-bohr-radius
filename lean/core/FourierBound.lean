import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Vector-valued finite Fourier transference used for von Neumann's inequality. -/
noncomputable section
namespace Bidisc.FourierBound
open scoped InnerProductSpace BigOperators
open Finset
variable {G E ι : Type*} [AddCommGroup G] [Fintype G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def transform (f : G → E) (χ : AddChar G ℂ) : E := ∑ i, χ i • f i

/-- Finite Parseval for arbitrary complex Hilbert-valued functions. -/
theorem parseval_inner (f g : G → E) :
    ∑ χ : AddChar G ℂ, ⟪transform f χ, transform g χ⟫_ℂ =
      (Fintype.card G : ℂ) * ∑ i, ⟪f i, g i⟫_ℂ := by
  classical
  have char (χ : AddChar G ℂ) (i j : G) : χ j * ((starRingEnd ℂ) (χ i)) = χ (j-i) := by
    simp [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
  calc
    _ = ∑ χ : AddChar G ℂ, ∑ i, ∑ j, χ (j-i) * ⟪f i,g j⟫_ℂ := by
      simp only [transform,sum_inner,inner_sum,inner_smul_left,inner_smul_right,Finset.mul_sum]
      apply sum_congr rfl
      intro χ _
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [← char χ i j]
      ring
    _ = ∑ i, ∑ j, (∑ χ : AddChar G ℂ, χ (j-i)) * ⟪f i,g j⟫_ℂ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      simp only [sum_mul]
    _ = _ := by simp [AddChar.sum_apply_eq_ite, sub_eq_zero, ite_mul, mul_sum]

theorem parseval (f : G → E) :
    ∑ χ : AddChar G ℂ, ‖transform f χ‖ ^ 2 = (Fintype.card G : ℝ) * ∑ i, ‖f i‖ ^ 2 := by
  have h := congrArg Complex.re (parseval_inner f f)
  have law (x : E) : (⟪x,x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  simpa only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero, law] using h

theorem transform_translate (f : G → E) (a : G) (χ : AddChar G ℂ) :
    transform (fun i => f (i+a)) χ = χ (-a) • transform f χ := by
  classical
  simp only [transform, Finset.smul_sum, smul_smul]
  apply Fintype.sum_equiv (Equiv.addRight a)
  intro i
  change χ i • f (i+a) = (χ (-a) * χ (i+a)) • f (i+a)
  rw [← AddChar.map_add_eq_mul]
  congr 2
  abel

/-- The ℓ² norm of a finite vector-valued translation polynomial on a finite
abelian group is bounded by its scalar Fourier multiplier sup-norm. -/
theorem convolution_bound (s : Finset ι) (c : ι → ℂ) (a : ι → G)
    (M : ℝ) (hm : ∀ χ : AddChar G ℂ, ‖∑ i ∈ s, c i * χ (-a i)‖ ≤ M) (f : G → E) :
    ∑ x, ‖∑ i ∈ s, c i • f (x+a i)‖^2 ≤ M^2 * ∑ x, ‖f x‖^2 := by
  classical
  let g (x : G) := ∑ i ∈ s, c i • f (x+a i)
  have diag (χ : AddChar G ℂ) : transform g χ = (∑ i ∈ s, c i*χ (-a i)) • transform f χ := by
    calc
      _ = ∑ i ∈ s, c i • transform (fun x => f (x+a i)) χ := by
        simp only [transform, g, smul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro x _
        exact smul_comm (χ x) (c i) _
      _ = _ := by simp only [transform_translate, sum_smul, smul_smul]
  have he (χ : AddChar G ℂ) : ‖transform g χ‖^2 ≤ M^2 * ‖transform f χ‖^2 := by
    rw [diag, norm_smul, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) (hm χ) 2
  have H := sum_le_sum (s := univ) (fun χ _ => he χ)
  rw [← mul_sum, parseval, parseval] at H
  have hc : (0 : ℝ) < Fintype.card G := by positivity
  apply (mul_le_mul_iff_right₀ hc).mp
  change (Fintype.card G : ℝ) * (∑ x, ‖g x‖^2) ≤ _
  calc
    _ ≤ M ^ 2 * ((Fintype.card G : ℝ) * ∑ i, ‖f i‖ ^ 2) := H
    _ = _ := by ring

end Bidisc.FourierBound
#print axioms Bidisc.FourierBound.convolution_bound
