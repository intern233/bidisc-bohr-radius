import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.Trace
noncomputable section
open Matrix
open scoped ComplexOrder InnerProductSpace ComplexConjugate
namespace Bidisc.CoeffGram
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- In the analytic-first Gram convention the coefficient vector in a tested
    linear combination is conjugate to the vector in the rank-one PSD matrix. -/
theorem trace_observation (v : ι → E) (u : ι → ℂ) :
    (Matrix.vecMulVec u (star u) * (Matrix.gram ℂ v).transpose).trace =
      (‖∑ i, star (u i) • v i‖^2 : ℝ) := by
  let X := ∑ i, star (u i) • v i
  calc
    _ = ⟪X,X⟫_ℂ := by
      simp only [X,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.vecMulVec_apply,Pi.star_apply,
        Matrix.transpose_apply,Matrix.gram_apply,sum_inner,inner_sum,inner_smul_left,inner_smul_right,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      simp only [Complex.star_def,Complex.conj_conj]; ring
    _ = _ := by rw [Complex.ofReal_pow]; exact inner_self_eq_norm_sq_to_K X

/-- Column used in the page-six rank-one observation certificate. -/
def observationColumn (o j : ι) (c : ℂ) (i : ι) :=
  (if i=j then 1 else 0) - star c * (if i=o then 1 else 0)

theorem observation_vector (o j : ι) (c : ℂ) (v : ι → E) :
    (∑ i, star (observationColumn o j c i) • v i) = v j - c • v o := by
  have hv (i : ι) : star (observationColumn o j c i) • v i =
      (if i=j then v i else 0) - (if i=o then c • v i else 0) := by
    unfold observationColumn; split_ifs <;> simp [sub_smul]
  simp only [hv,Finset.sum_sub_distrib]
  simp

theorem prediction_trace (o j : ι) (c : ℂ) (v : ι → E) :
    let u := observationColumn o j c
    (Matrix.vecMulVec u (star u) * (Matrix.gram ℂ v).transpose).trace =
      (‖v j - c • v o‖^2 : ℝ) := by
  dsimp only
  rw [trace_observation,observation_vector]

#print axioms prediction_trace
end Bidisc.CoeffGram
