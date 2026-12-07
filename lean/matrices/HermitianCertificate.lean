import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-! # Soundness of Hermitian positive-definiteness certificates

The degree-ten localization checker prints a positive result if its exact
Gaussian-integer congruence has diagonals greater than the sums of the absolute
real and imaginary parts of each off-diagonal row. These lemmas prove the
underlying rule for any complex Hermitian square matrix, independently of how
the change of coordinates was found. -/

open scoped BigOperators Matrix ComplexOrder MatrixOrder

namespace BidiscBohr.Certificate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A Hermitian matrix whose diagonal real parts strictly exceed the sum of
off-diagonal moduli is positive definite. -/
theorem posDef_of_row_dominance {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hrow : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ < (A i i).re) : A.PosDef := by
  apply hA.posDef_iff_eigenvalues_pos.mpr
  intro i
  let r := hA.eigenvalues i
  have hs : (r : ℂ) ∈ spectrum ℂ A :=
    spectrum.algebraMap_mem ℂ (hA.eigenvalues_mem_spectrum_real i)
  have heig : Module.End.HasEigenvalue (Matrix.toLin' A) (r : ℂ) := by
    apply Module.End.hasEigenvalue_iff_mem_spectrum.mpr
    change (r : ℂ) ∈ spectrum ℂ (Matrix.toLinAlgEquiv' A)
    rwa [AlgEquiv.spectrum_eq]
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball heig
  have hnorm : ‖A k k - (r : ℂ)‖ ≤ ∑ j ∈ Finset.univ.erase k, ‖A k j‖ :=
    mem_closedBall_iff_norm'.mp hk
  have hreal := (Complex.re_le_norm (A k k - (r : ℂ))).trans hnorm
  have hlt := hreal.trans_lt (hrow k)
  simp only [Complex.sub_re, Complex.ofReal_re] at hlt
  change 0 < r
  linarith

/-- The exact entrywise test uses only real addition, absolute value, and
comparison. It avoids numerical complex square roots. -/
theorem posDef_of_rectangular_row_dominance {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hrow : ∀ i, ∑ j ∈ Finset.univ.erase i, (|(A i j).re| + |(A i j).im|) < (A i i).re) :
    A.PosDef := by
  apply posDef_of_row_dominance hA
  intro i
  exact (Finset.sum_le_sum (fun j _ ↦ Complex.norm_le_abs_re_add_abs_im (A i j))).trans_lt (hrow i)

/-- Proving strict positivity after a square congruence certifies both that
the proposed transformation is invertible and that the original is positive. -/
theorem recover_posDef_from_congruence {A L : Matrix ι ι ℂ}
    (h : (L * A * L.conjTranspose).PosDef) : IsUnit L ∧ A.PosDef := by
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit).ne_zero
  rw [Matrix.det_mul, Matrix.det_mul] at hdet
  have hLdet : L.det ≠ 0 := by
    intro hzero
    simp [hzero] at hdet
  have hL : IsUnit L := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hLdet)
  exact ⟨hL, (Matrix.IsUnit.posDef_star_right_conjugate_iff hL).mp h⟩

/-- Composite soundness statement for Gaussian-integer row certificates.
The congruence may be chosen heuristically; no a priori invertibility assumption is needed. -/
theorem checked_congruence_posDef {A L : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hrow : let M := L * A * L.conjTranspose
            ∀ i, ∑ j ∈ Finset.univ.erase i, (|(M i j).re| + |(M i j).im|) < (M i i).re) :
    IsUnit L ∧ A.PosDef := by
  apply recover_posDef_from_congruence (L := L)
  exact posDef_of_rectangular_row_dominance (Matrix.isHermitian_mul_mul_conjTranspose L hA) hrow

/-- A shared positive denominator can be cleared in every row. An exporter
only needs to supply exact integer real/imaginary parts for the transformed
matrix and prove the entrywise identification. -/
theorem checked_integer_congruence {A L : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (X Y : Matrix ι ι ℤ) {d : ℝ} (hd : 0 < d)
    (hentries : ∀ i j, (L * A * L.conjTranspose) i j =
      (⟨(X i j : ℝ) / d, (Y i j : ℝ) / d⟩ : ℂ))
    (hrows : ∀ i, ∑ j ∈ Finset.univ.erase i, (|X i j| + |Y i j|) < X i i) :
    IsUnit L ∧ A.PosDef := by
  apply checked_congruence_posDef hA
  dsimp only
  intro i
  simp only [hentries, abs_div, abs_of_pos hd, ← add_div, ← Finset.sum_div]
  apply (div_lt_div_iff_of_pos_right hd).mpr
  exact_mod_cast hrows i

/-- Compress a positive block matrix along the column (I, u I). A unit-modulus
phase gives exactly the affine Hermitian matrix used in the degree-ten SDP. -/
theorem phase_compression {P Q U : Matrix ι ι ℂ} {u : ℂ} (hu : star u * u = 1)
    (h : (Matrix.fromBlocks P U U.conjTranspose Q).PosSemidef) :
    (P + u • U + star u • U.conjTranspose + Q).PosSemidef := by
  let T : Matrix (ι ⊕ ι) ι ℂ := Matrix.fromRows 1 (u • 1)
  have hT := h.conjTranspose_mul_mul_same T
  dsimp [T] at hT
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows] at hT
  simp only [Matrix.conjTranspose_one, Matrix.conjTranspose_smul, one_mul, mul_one,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_smul] at hT
  have huu : u * star u = 1 := (mul_comm _ _).trans hu
  simpa only [huu, one_smul, add_assoc, add_comm, add_left_comm] using hT

/-- The degree-ten dual-certificate assembly works for any finite list of
coefficient indices. A single residual matrix and the phase-independent
block tests imply positivity for every simultaneous choice of phases. -/
theorem sum_of_phase_blocks {κ : Type*} [Fintype κ] {D : Matrix ι ι ℂ}
    {P Q U : κ → Matrix ι ι ℂ} (u : κ → ℂ) (hu : ∀ k, star (u k) * u k = 1)
    (hres : (D - ∑ k, (P k + Q k)).PosSemidef)
    (hblock : ∀ k, (Matrix.fromBlocks (P k) (U k) (U k).conjTranspose (Q k)).PosSemidef) :
    (D + ∑ k, (u k • U k + star (u k) • (U k).conjTranspose)).PosSemidef := by
  have hs := hres.add (Matrix.posSemidef_sum Finset.univ fun k _ ↦ phase_compression (hu k) (hblock k))
  convert hs using 1
  simp only [Finset.sum_add_distrib]
  abel

/-- The trace pairing of two positive semidefinite matrices is nonnegative
even though their product may fail to be Hermitian. -/
theorem trace_pairing_nonneg {D G : Matrix ι ι ℂ} (hD : D.PosSemidef) (hG : G.PosSemidef) :
    0 ≤ (D * G).trace := by
  classical
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG.nonneg
  have h := (hD.mul_mul_conjTranspose_same B).trace_nonneg
  simpa only [Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc,
    Matrix.trace_mul_cycle D B.conjTranspose B] using! h

/-- Pair the dual sum with a PSD Gram matrix, as in the finite Agler data. -/
theorem phase_slack_nonneg {κ : Type*} [Fintype κ] {D G : Matrix ι ι ℂ}
    {P Q U : κ → Matrix ι ι ℂ} (u : κ → ℂ) (hu : ∀ k, star (u k) * u k = 1)
    (hres : (D - ∑ k, (P k + Q k)).PosSemidef)
    (hblock : ∀ k, (Matrix.fromBlocks (P k) (U k) (U k).conjTranspose (Q k)).PosSemidef)
    (hG : G.PosSemidef) :
    0 ≤ ((D + ∑ k, (u k • U k + star (u k) • (U k).conjTranspose)) * G).trace :=
  trace_pairing_nonneg (sum_of_phase_blocks u hu hres hblock) hG

end BidiscBohr.Certificate
