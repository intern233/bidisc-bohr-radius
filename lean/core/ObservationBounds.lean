import Observation
import HermitianCertificate
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
noncomputable section
open Matrix
open scoped ComplexOrder InnerProductSpace
namespace Bidisc.CoeffGram
variable {ι κ E : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Gram matrix for an unscaled feature vector family; the SDP input is twice this matrix. -/
abbrev featureMatrix (v : ι → E) : Matrix ι ι ℂ := (Matrix.gram ℂ v).transpose

/-- Principal observation at each selected column, in its actual certificate convention. -/
def observationMatrix (o : ι) (j : κ → ι) (c : κ → ℂ) : Matrix ι ι ℂ :=
  ∑ k, Matrix.vecMulVec (observationColumn o (j k) (c k)) (star (observationColumn o (j k) (c k)))

theorem sum_prediction_trace (o : ι) (j : κ → ι) (c : κ → ℂ) (v : ι → E) :
    ((observationMatrix o j c * featureMatrix v).trace).re = ∑ k, ‖v (j k)-c k • v o‖^2 := by
  simp only [observationMatrix,Finset.sum_mul,Matrix.trace_sum,featureMatrix,prediction_trace,
    Complex.re_sum,Complex.ofReal_re]

/-- Taking the trace of the observation lower bound against the actual Gram matrix
    controls the full sum of squared prediction residuals. -/
theorem prediction_residual_bound (D : Matrix ι ι ℂ) (o : ι) (j : κ → ι) (c : κ → ℂ)
    (v : ι → E) {t : ℝ} (ht : 0<t)
    (hD : (D - t⁻¹ • observationMatrix o j c).PosSemidef) :
    2 * ∑ k, ‖v (j k)-c k • v o‖^2 ≤ t * (D * (featureMatrix v + featureMatrix v)).trace.re := by
  have hp := (Complex.nonneg_iff.mp (BidiscBohr.Certificate.trace_pairing_nonneg hD
    (Matrix.posSemidef_gram ℂ v).transpose)).1
  rw [sub_mul,Matrix.trace_sub,Complex.sub_re,smul_mul_assoc,Matrix.trace_smul,
    Complex.smul_re,smul_eq_mul,sum_prediction_trace] at hp
  rw [Matrix.mul_add,Matrix.trace_add,Complex.add_re]
  have hbound := mul_le_mul_of_nonneg_left (sub_nonneg.mp hp) ht.le
  rw [← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul] at hbound
  linarith

/-- Deleting the base row and column does not change the trace pairing for a
    vector family vanishing at its base. -/
theorem trace_delete_base (D : Matrix ι ι ℂ) (v : ι → E) (o : ι) (hv : v o=0) :
    (D * featureMatrix v).trace =
      (D.submatrix ((↑) : {i : ι // i≠o} → ι) ((↑) : {i : ι // i≠o} → ι) * featureMatrix (fun i : {i : ι // i≠o} => v i)).trace := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.submatrix_apply,featureMatrix,
    Matrix.transpose_apply,Matrix.gram_apply]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ o]
  simp only [hv,inner_zero_left,mul_zero,Finset.sum_const_zero,zero_add]
  apply Finset.sum_congr rfl; intro i _
  rw [Fintype.sum_eq_add_sum_subtype_ne _ o]
  simp [hv]

/-- Splitting each feature coefficient into an orthogonal component and its
    residual splits the actual Gram into two positive Gram matrices. -/
theorem gram_split (S : Submodule ℂ E) [S.HasOrthogonalProjection] (v : ι → E) :
    featureMatrix v = featureMatrix (fun i => S.starProjection (v i)) +
      featureMatrix (fun i => v i - S.starProjection (v i)) := by
  ext i j
  change ⟪v j,v i⟫_ℂ = ⟪S.starProjection (v j),S.starProjection (v i)⟫_ℂ +
    ⟪v j - S.starProjection (v j),v i - S.starProjection (v i)⟫_ℂ
  have h1 : ⟪S.starProjection (v j),v i-S.starProjection (v i)⟫_ℂ = 0 :=
    (S.sub_starProjection_mem_orthogonal (v i)) _ (S.starProjection_apply_mem _)
  have h2 : ⟪v j-S.starProjection (v j),S.starProjection (v i)⟫_ℂ = 0 := by
    rw [← inner_conj_symm]
    simp [(S.sub_starProjection_mem_orthogonal (v j)) _ (S.starProjection_apply_mem (v i))]
  rw [← add_zero ⟪S.starProjection (v j),S.starProjection (v i)⟫_ℂ,← h1,← inner_add_right,add_sub_cancel]
  rw [← zero_add ⟪v j - S.starProjection (v j),v i-S.starProjection (v i)⟫_ℂ,← h2,← inner_add_right,add_sub_cancel,← inner_add_left,add_sub_cancel]

/-- Diagonal selector on the nonconstant principal submatrix. -/
def modeSelector (j : κ → ι) : Matrix ι ι ℂ := ∑ k, Matrix.single (j k) (j k) 1

theorem mode_trace (j : κ → ι) (v : ι → E) :
    (modeSelector j * featureMatrix v).trace.re = ∑ k, ‖v (j k)‖^2 := by
  simp only [modeSelector,Finset.sum_mul,Matrix.trace_sum,Matrix.trace_single_mul,
    one_smul,featureMatrix,Matrix.transpose_apply,Matrix.gram_apply,Complex.re_sum]
  exact Finset.sum_congr rfl (fun k _ => inner_self_eq_norm_sq (𝕜 := ℂ) (v (j k)))

/-- The principal-block lower bound controls the true orthogonal residuals, even
    though the constant row/column of D need not dominate the mode selector. -/
theorem projected_residual_bound (D : Matrix ι ι ℂ) (hD : D.PosSemidef) (o : ι)
    (j : κ → {i : ι // i≠o}) (v : ι → E) (S : Submodule ℂ E) [S.HasOrthogonalProjection]
    (ho : v o ∈ S) (t : ℝ)
    (hb : (D.submatrix ((↑) : {i : ι // i≠o} → ι) ((↑) : {i : ι // i≠o} → ι) -
      t • modeSelector j).PosSemidef) :
    2*t*(∑ k, ‖v (j k) - S.starProjection (v (j k))‖^2) ≤
      (D * (featureMatrix v+featureMatrix v)).trace.re := by
  let q (i : ι) := v i-S.starProjection (v i)
  let p (i : ι) := S.starProjection (v i)
  have hq : q o = 0 := by simp [q,S.starProjection_eq_self_iff.mpr ho]
  have hS := (Complex.nonneg_iff.mp (BidiscBohr.Certificate.trace_pairing_nonneg hb
    (Matrix.posSemidef_gram ℂ (fun i : {i : ι // i≠o} => q i)).transpose)).1
  change 0 ≤ ((_ - t • _) * featureMatrix (fun i : {i : ι // i≠o} => q i)).trace.re at hS
  rw [sub_mul,Matrix.trace_sub,Complex.sub_re,smul_mul_assoc,Matrix.trace_smul,
    Complex.smul_re,smul_eq_mul,mode_trace,← trace_delete_base D q o hq] at hS
  have hP := (Complex.nonneg_iff.mp (BidiscBohr.Certificate.trace_pairing_nonneg hD
    (Matrix.posSemidef_gram ℂ p).transpose)).1
  change 0≤(D*featureMatrix p).trace.re at hP
  have e : (D * featureMatrix v).trace.re = (D*featureMatrix p).trace.re + (D*featureMatrix q).trace.re := by
    rw [gram_split S v,Matrix.mul_add,Matrix.trace_add,Complex.add_re]
  rw [Matrix.mul_add,Matrix.trace_add,Complex.add_re,e]
  change 2*t*(∑ k, ‖q (j k)‖^2) ≤ _
  linarith

#print axioms projected_residual_bound

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The two tested state directions may have different Hilbert spaces. Summing
    the two trace inequalities gives the paper's unscaled 2300 δ / 2 bound. -/
theorem two_prediction_residuals (D₁ D₂ : Matrix ι ι ℂ) (o : ι) (j : κ → ι) (c₁ c₂ : κ → ℂ)
    (u : ι → E) (v : ι → F) {δ : ℝ}
    (h₁ : (D₁ - (2300:ℝ)⁻¹ • observationMatrix o j c₁).PosSemidef)
    (h₂ : (D₂ - (2300:ℝ)⁻¹ • observationMatrix o j c₂).PosSemidef)
    (hδ : (D₁*(featureMatrix u+featureMatrix u)).trace.re +
      (D₂*(featureMatrix v+featureMatrix v)).trace.re = δ) :
    (∑ k, ‖u (j k)-c₁ k • u o‖^2)+(∑ k, ‖v (j k)-c₂ k • v o‖^2) ≤ 2300*δ/2 := by
  have hx := prediction_residual_bound D₁ o j c₁ u (by norm_num : (0:ℝ)<2300) h₁
  have hy := prediction_residual_bound D₂ o j c₂ v (by norm_num : (0:ℝ)<2300) h₂
  linarith

/-- The two actual perpendicular feature prediction columns give the second
    squared-norm inequality used for the compression loss. -/
theorem two_projected_residuals (D₁ D₂ : Matrix ι ι ℂ) (hD₁ : D₁.PosSemidef) (hD₂ : D₂.PosSemidef)
    (o : ι) (j : κ → {i : ι // i≠o}) (u : ι → E) (v : ι → F)
    (S : Submodule ℂ E) (T : Submodule ℂ F) [S.HasOrthogonalProjection] [T.HasOrthogonalProjection]
    (hu : u o ∈ S) (hv : v o ∈ T) {δ : ℝ}
    (h₁ : (D₁.submatrix ((↑) : {i : ι // i≠o} → ι) ((↑) : {i : ι // i≠o} → ι) -
      (7/2000:ℝ) • modeSelector j).PosSemidef)
    (h₂ : (D₂.submatrix ((↑) : {i : ι // i≠o} → ι) ((↑) : {i : ι // i≠o} → ι) -
      (7/2000:ℝ) • modeSelector j).PosSemidef)
    (hδ : (D₁*(featureMatrix u+featureMatrix u)).trace.re +
      (D₂*(featureMatrix v+featureMatrix v)).trace.re = δ) :
    2*(7/2000:ℝ)*((∑ k, ‖u (j k)-S.starProjection (u (j k))‖^2)+
      (∑ k, ‖v (j k)-T.starProjection (v (j k))‖^2)) ≤ δ := by
  have hx := projected_residual_bound D₁ hD₁ o j u S hu (7/2000) h₁
  have hy := projected_residual_bound D₂ hD₂ o j v T hv (7/2000) h₂
  linarith

#print axioms two_prediction_residuals
#print axioms two_projected_residuals

#print axioms prediction_residual_bound
#print axioms trace_delete_base
#print axioms gram_split
end Bidisc.CoeffGram
