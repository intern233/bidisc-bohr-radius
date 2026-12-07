import GramCertificate
import KernelMatrixArithmetic

open scoped Matrix ComplexOrder MatrixOrder BigOperators

namespace BidiscBohr.Certificate.KernelMatrix

theorem isum_eq_range (f : ℕ → ℤ) (n : ℕ) :
    isum f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [isum]
  | succ n ih => simp [isum, ih, Finset.sum_range_succ]

theorem isum_eq_fin (f : ℕ → ℤ) (n : ℕ) :
    isum f n = ∑ j : Fin n, f j.val := by
  rw [isum_eq_range, Fin.sum_univ_eq_sum_range]

def restrict (n : ℕ) (f : ℕ → ℕ → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => f i.val j.val

theorem verified_table_posDef {n : ℕ} {s : ℤ} {a b : ℕ → ℕ → ℤ}
    (hs : 0 < s) (hsymm : symmetric n a = true) (hrows : rowsOK n s a b = true) :
    (complexify (restrict n a)).PosDef := by
  let M : Matrix (Fin n) (Fin n) ℤ := fun i j => s^2 * a i.val j.val
  let B := restrict n b
  let R := M - B * B.transpose
  have hentry (i j : Fin n) : R i j = residual n s a b i.val j.val := by
    change s^2 * a i.val j.val - (B * B.transpose) i j = residual n s a b i.val j.val
    simp [B, Matrix.mul_apply, Matrix.transpose_apply, restrict, residual, isum_eq_fin]
  have hMsym (i j : Fin n) : M j i = M i j := by
    let h := (allUpTo_spec _ _).mp hsymm j.val j.isLt
    have hij := of_decide_eq_true ((allUpTo_spec _ _).mp h i.val i.isLt)
    change s^2 * a j.val i.val = s^2 * a i.val j.val
    rw [hij]
  have hRsym (i j : Fin n) : R j i = R i j := by
    change M j i - (B * B.transpose) j i = M i j - (B * B.transpose) i j
    rw [hMsym i j, (Matrix.isSymm_mul_transpose_self B).apply i j]
  have hRrows (i : Fin n) :
      ∑ j ∈ Finset.univ.erase i, |R i j| < R i i := by
    have hraw := of_decide_eq_true ((allUpTo_spec _ _).mp hrows i.val i.isLt)
    have hint : isum (fun j => Int.ofNat (residual n s a b i.val j).natAbs) n <
        2 * residual n s a b i.val i.val := hraw
    rw [isum_eq_fin] at hint
    have hfull : ∑ j, |R i j| < 2 * R i i := by
      simpa only [hentry, Int.ofNat_eq_natCast, Int.natCast_natAbs] using hint
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    linarith [le_abs_self (R i i)]
  have h := posDef_of_gram_residual hRsym hRrows
  have heq : complexify M = ((s : ℝ) ^ 2) • complexify (restrict n a) := by
    ext i j
    change ((s^2 * a i.val j.val : ℤ) : ℂ) = (s : ℝ)^2 • ((a i.val j.val : ℤ) : ℂ)
    simp [Complex.real_smul]
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hsq : 0 < (s : ℝ)^2 := sq_pos_of_pos hsR
  have hM : (complexify M).PosDef := h
  rw [heq] at hM
  have hf := hM.smul (inv_pos.mpr hsq)
  simpa only [smul_smul, inv_mul_cancel₀ hsq.ne', one_smul] using hf

end BidiscBohr.Certificate.KernelMatrix
