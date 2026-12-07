import C59a
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace

noncomputable section
namespace Bohr135.Bootstrap
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The Gram trace is the sum of squared true column norms in every orthonormal basis. -/
theorem gram_trace (T : E →L[ℂ] E) (b : OrthonormalBasis (Fin 2) ℂ E) :
    ((LinearMap.trace ℂ E (T.toLinearMap.adjoint ∘ₗ T.toLinearMap)).re) =
      ‖T (b 0)‖^2+‖T (b 1)‖^2 := by
  rw [LinearMap.trace_eq_sum_inner _ b,Fin.sum_univ_two]
  simp [LinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow]

theorem right_singular_basis (T : E →L[ℂ] E) (hdim : Module.finrank ℂ E=2) :
    ∃ b : OrthonormalBasis (Fin 2) ℂ E, ∀ i j : Fin 2,
      ⟪T (b i),T (b j)⟫_ℂ = ((‖T (b j)‖^2:ℝ):ℂ)*(if i=j then 1 else 0) := by
  let hsym := T.toLinearMap.isSymmetric_adjoint_comp_self
  let b := hsym.eigenvectorBasis hdim
  let evals := hsym.eigenvalues hdim
  have diag (i j : Fin 2) : ⟪T (b i),T (b j)⟫_ℂ = ((evals j:ℝ):ℂ)*(if i=j then 1 else 0) := by
    change ⟪T.toLinearMap (b i),T.toLinearMap (b j)⟫_ℂ = _
    rw [← LinearMap.adjoint_inner_right]
    change ⟪b i,(T.toLinearMap.adjoint ∘ₗ T.toLinearMap) (b j)⟫_ℂ = _
    rw [hsym.apply_eigenvectorBasis hdim j,inner_smul_right]
    change (evals j:ℂ)*⟪b i,b j⟫_ℂ=_
    rw [orthonormal_iff_ite.mp b.orthonormal]
  have he (j : Fin 2) : ((‖T (b j)‖^2:ℝ):ℂ)=(evals j:ℂ) := by
    simpa [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow] using diag j j
  exact ⟨b,fun i j => (diag i j).trans (by rw [he])⟩

/-- Normalize the nonzero orthogonal images to build the left singular basis. -/
theorem left_singular_basis (T : E →L[ℂ] E) (hdim : Module.finrank ℂ E=2)
    (b : OrthonormalBasis (Fin 2) ℂ E) (hpos : ∀ i, 0<‖T (b i)‖)
    (hdiag : ∀ i j : Fin 2,
      ⟪T (b i),T (b j)⟫_ℂ = ((‖T (b j)‖^2:ℝ):ℂ)*(if i=j then 1 else 0)) :
    ∃ c : OrthonormalBasis (Fin 2) ℂ E, ∀ i, T (b i) = (‖T (b i)‖:ℂ) • c i := by
  let w (i : Fin 2) := ((‖T (b i)‖:ℂ)⁻¹) • T (b i)
  have hn (i : Fin 2) : (‖T (b i)‖:ℂ)≠0 := by exact_mod_cast (hpos i).ne'
  have ho : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [w,inner_smul_left,inner_smul_right,hdiag,map_inv₀,Complex.conj_ofReal]
    by_cases heq : i=j
    · subst j
      simp only [if_pos rfl,mul_one,Complex.ofReal_pow]
      field_simp [hn]
    · simp [heq]
  let d := basisOfLinearIndependentOfCardEqFinrank ho.linearIndependent (by simpa using hdim.symm)
  have hd : (d : Fin 2 → E) = w := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let c := d.toOrthonormalBasis (by rw [hd]; exact ho)
  refine ⟨c,fun i => ?_⟩
  have hc : (c : Fin 2 → E) = w := (Module.Basis.coe_toOrthonormalBasis _ _).trans hd
  change T (b i) = (‖T (b i)‖:ℂ) • (c:Fin 2 → E) i
  rw [hc]
  simp [w,smul_smul,hn]

#print axioms gram_trace
#print axioms right_singular_basis
#print axioms left_singular_basis
end Bohr135.Bootstrap
