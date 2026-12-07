import HermitianCertificate

open scoped Matrix MatrixOrder ComplexOrder BigOperators
namespace BidiscBohr.Certificate

/-- The nε diagonal allowance used by the phase checker absorbs any
Hermitian matrix with strict entry-norm error smaller than ε. -/
theorem dyadic_allowance {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix ι ι ℂ} (hE : E.IsHermitian) {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ i j, ‖E i j‖ < ε) :
    (((Fintype.card ι : ℝ)*ε) • (1 : Matrix ι ι ℂ)+E).PosDef := by
  let c : ℝ := (Fintype.card ι : ℝ)*ε
  have hD : (c • (1 : Matrix ι ι ℂ)+E).IsHermitian :=
    ((Matrix.isHermitian_one : (1 : Matrix ι ι ℂ).IsHermitian).smul (show IsSelfAdjoint c by simp [IsSelfAdjoint])).add hE
  apply posDef_of_row_dominance hD
  intro i
  have ho : ∑ j ∈ Finset.univ.erase i, ‖(c • (1 : Matrix ι ι ℂ)+E) i j‖ ≤
      ((Finset.univ.erase i).card : ℝ)*ε := by
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase i, ε := by
        apply Finset.sum_le_sum
        intro j hj
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        simpa [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij] using (herr i j).le
      _ = _ := by simp
  have hc : ((Finset.univ.erase i).card : ℝ)+1=(Fintype.card ι : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one (Finset.mem_univ i)
  have hz := (Complex.abs_re_le_norm (E i i)).trans_lt (herr i i)
  have hre := (abs_lt.mp hz).1
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq, Complex.add_re,
    Complex.smul_re,Complex.one_re,smul_eq_mul,mul_one]
  dsimp [c] at *
  nlinarith

end BidiscBohr.Certificate
