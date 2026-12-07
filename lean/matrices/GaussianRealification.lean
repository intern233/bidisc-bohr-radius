import HermitianCertificate

open scoped Matrix MatrixOrder ComplexOrder
namespace BidiscBohr.Certificate

/-- A realification certificate checked by the real-integer Gram verifier
also certifies the underlying Gaussian-rational Hermitian pencil. -/
theorem posSemidef_of_realification {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℂ} (hY : Y.conjTranspose = -Y)
    (h : (Matrix.fromBlocks X (-Y) Y X).PosSemidef) :
    (X + Complex.I • Y).PosSemidef := by
  have hu : star (-Complex.I) * (-Complex.I) = 1 := by simp [Complex.star_def]
  have h' : (Matrix.fromBlocks X (-Y) (-Y).conjTranspose X).PosSemidef := by
    simpa only [Matrix.conjTranspose_neg, hY, neg_neg] using h
  have hs := phase_compression hu h'
  have he : X + (-Complex.I) • (-Y) + star (-Complex.I) • (-Y).conjTranspose + X =
      (X+Complex.I • Y)+(X+Complex.I • Y) := by
    simp only [neg_smul, smul_neg, neg_neg, star_neg, Complex.star_def,
      Complex.conj_I, Matrix.conjTranspose_neg, hY]
    abel
  rw [he] at hs
  have hr := hs.smul (by norm_num : (0:ℝ) ≤ 1/2)
  convert hr using 1
  rw [← two_smul ℝ (X+Complex.I • Y), smul_smul]
  norm_num

end BidiscBohr.Certificate
