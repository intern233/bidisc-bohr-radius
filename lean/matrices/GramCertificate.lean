import HermitianCertificate

open scoped Matrix ComplexOrder MatrixOrder BigOperators

namespace BidiscBohr.Certificate

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- View an integer symbol table as a complex matrix. -/
def complexify (M : Matrix ι ι ℤ) : Matrix ι ι ℂ :=
  M.map (Int.castRingHom ℂ)

theorem complexify_real_posDef {M : Matrix ι ι ℤ}
    (hs : ∀ i j, M j i = M i j)
    (hr : ∀ i, ∑ j ∈ Finset.univ.erase i, |M i j| < M i i) :
    (complexify M).PosDef := by
  apply posDef_of_rectangular_row_dominance
  · apply Matrix.IsHermitian.ext
    intro i j
    simp [complexify, hs i j]
  · intro i
    simp [complexify, -Finset.sum_erase_eq_sub]
    exact_mod_cast hr i

/-- Subtracting an integral Gram factor from an integer candidate leaves an
integer residual. Its strict diagonal dominance certifies the original. -/
theorem posDef_of_gram_residual {M B : Matrix ι ι ℤ}
    (hs : ∀ i j, (M - B * B.transpose) j i = (M - B * B.transpose) i j)
    (hr : ∀ i, ∑ j ∈ Finset.univ.erase i, |(M - B * B.transpose) i j| <
      (M - B * B.transpose) i i) : (complexify M).PosDef := by
  have hR := complexify_real_posDef hs hr
  have hG := Matrix.posSemidef_self_mul_conjTranspose (complexify B)
  have h := hR.add_posSemidef hG
  have hid : complexify (M - B * B.transpose) =
      complexify M - complexify B * (complexify B).conjTranspose := by
    ext i j
    simp [complexify, Matrix.mul_apply]
  rw [hid, sub_add_cancel] at h
  exact h

end BidiscBohr.Certificate
