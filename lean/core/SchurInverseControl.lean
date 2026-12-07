import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
noncomputable section
open Matrix
open scoped Matrix.Norms.Operator NNReal
namespace BidiscBohr.SchurCert
abbrev M := Matrix (Fin 66) (Fin 66) ℂ

theorem operator_bound (A : M) {ε : ℝ} (he : 0≤ε) (h : ∀ i j, ‖A i j‖≤ε) : ‖A‖≤66*ε := by
  let t : ℝ≥0 := ⟨ε,he⟩
  have h' (i j : Fin 66) : ‖A i j‖₊≤t := h i j
  have hk : (Finset.univ : Finset (Fin 66)).sup (fun i => ∑ j, ‖A i j‖₊) ≤ 66*t := by
    apply Finset.sup_le; intro i _
    calc
      _ ≤ ∑ _j : Fin 66,t := Finset.sum_le_sum (fun j _ => h' i j)
      _ = _ := by simp
  rw [Matrix.linfty_opNorm_def]
  exact_mod_cast hk

theorem entry_le_operator (A : M) (i j : Fin 66) : ‖A i j‖≤‖A‖ := by
  have h : ‖A i j‖₊≤∑ k, ‖A i k‖₊ :=
    Finset.single_le_sum (f := fun k => ‖A i k‖₊) (fun _ _ => bot_le) (Finset.mem_univ j)
  have hs := (Finset.le_sup (f:=fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ i))
  rw [Matrix.linfty_opNorm_def]
  exact_mod_cast h.trans hs

/-- A dyadic candidate X is accepted solely by its entry magnitudes and the
integer-checkable residual. The statement constructs invertibility and bounds
the error of the exact inverse in the operator row-sum norm. -/
theorem inverse_posterior (A X : M)
    (hx : ∀ i j, ‖X i j‖ ≤ (2:ℝ)^45)
    (hr : ∀ i j, ‖(1-A*X) i j‖ ≤ 1/(2:ℝ)^176) :
    IsUnit A.det ∧ ‖A⁻¹-X‖ ≤ 1/(2:ℝ)^116 := by
  have hX : ‖X‖≤(2:ℝ)^52 := (operator_bound X (by positivity) hx).trans (by norm_num)
  have hR : ‖1-A*X‖≤1/(2:ℝ)^169 := (operator_bound _ (by positivity) hr).trans (by norm_num)
  have hi : IsUnit (A*X) := by
    let u := Units.oneSub (1-A*X) (hR.trans_lt (by norm_num))
    have he : (u:M) = A*X := by rw [show (u:M)=1-(1-A*X) from Units.val_oneSub _ _]; abel
    exact he ▸ u.isUnit
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hi
  rw [Matrix.det_mul] at hdet
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr (fun hz => by simp [hz] at hdet)
  have er : A⁻¹*(1-A*X)=A⁻¹-X := by rw [mul_sub,mul_one,← mul_assoc,Matrix.nonsing_inv_mul A hA,one_mul]
  have hE : ‖A⁻¹-X‖ ≤ ‖A⁻¹‖*(1/(2:ℝ)^169) := by
    rw [← er]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hR (norm_nonneg _))
  have tri : ‖A⁻¹‖≤‖A⁻¹-X‖+‖X‖ := by simpa using norm_add_le (A⁻¹-X) X
  have high : ‖A⁻¹‖≤(2:ℝ)^53 := by linarith only [hE,tri,hX]
  exact ⟨hA,hE.trans ((mul_le_mul_of_nonneg_right high (by positivity)).trans (by norm_num))⟩

def trueBase (P Q U : M) : M :=
  (1/2:ℝ) • (P+Q + (U*Q⁻¹)*U.conjTranspose + (U.conjTranspose*P⁻¹)*U)

def approxBase (P Q U X Y : M) : M :=
  (1/2:ℝ) • (P+Q + (U*Y)*U.conjTranspose + (U.conjTranspose*X)*U)

/-- Substituting two certified approximate inverses into one polar Schur
matrix affects no entry by more than 2^-98. -/
theorem schur_posterior (P Q U X Y : M)
    (hX : ∀ i j, ‖X i j‖≤(2:ℝ)^45) (hY : ∀ i j, ‖Y i j‖≤(2:ℝ)^45)
    (hP : ∀ i j, ‖(1-P*X) i j‖≤1/(2:ℝ)^176) (hQ : ∀ i j, ‖(1-Q*Y) i j‖≤1/(2:ℝ)^176)
    (hu : ∀ i j, ‖U i j‖≤4) (i j : Fin 66) :
    ‖(trueBase P Q U-approxBase P Q U X Y) i j‖ ≤1/(2:ℝ)^98 := by
  have hU : ‖U‖≤(2:ℝ)^9 := (operator_bound _ (by norm_num) hu).trans (by norm_num)
  have hUt : ‖U.conjTranspose‖≤(2:ℝ)^9 :=
    (operator_bound _ (by norm_num : (0:ℝ)≤4) (fun i j => by simpa using hu j i)).trans (by norm_num)
  have sand (A B R : M) (hA : ‖A‖≤(2:ℝ)^9) (hB : ‖B‖≤(2:ℝ)^9)
      (hR : ‖R‖≤1/(2:ℝ)^116) : ‖A*R*B‖ ≤ 1/(2:ℝ)^98 := by
    calc
      _ ≤ (‖A‖*‖R‖)*‖B‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ((2:ℝ)^9*(1/2^116))*2^9 := mul_le_mul (mul_le_mul hA hR (norm_nonneg _) (by positivity)) hB (norm_nonneg _) (by positivity)
      _ = _ := by norm_num
  have e : trueBase P Q U-approxBase P Q U X Y =
      (1/2:ℝ) • (U*(Q⁻¹-Y)*U.conjTranspose + U.conjTranspose*(P⁻¹-X)*U) := by
    unfold trueBase approxBase
    rw [← smul_sub]; congr 1
    simp only [mul_sub,sub_mul]; abel
  rw [e]
  apply (entry_le_operator _ i j).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have hsum := (norm_add_le _ _).trans (add_le_add (sand _ _ _ hU hUt (inverse_posterior _ _ hY hQ).2)
      (sand _ _ _ hUt hU (inverse_posterior _ _ hX hP).2))
  linarith only [hsum]

#print axioms inverse_posterior
#print axioms schur_posterior
end BidiscBohr.SchurCert
