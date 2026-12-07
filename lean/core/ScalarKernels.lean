import PositiveKernels

/-! Converting a positive complex matrix on an arbitrary set to the
operator-valued reproducing kernel on the one-dimensional space ℂ. -/
noncomputable section
namespace Bidisc.Agler
open scoped InnerProductSpace ComplexOrder
variable {ι : Type*}

def liftKernel (A : Matrix ι ι ℂ) : Kernel ι := fun i j => A i j • (1 : ℂ →L[ℂ] ℂ)

@[simp] theorem liftKernel_apply (A : Matrix ι ι ℂ) (i j : ι) (x : ℂ) :
    liftKernel A i j x = A i j * x := rfl

/-- Scalar matrix positivity, tested on all finitely supported vectors, gives
the positivity required by the vector-valued RKHS constructor. -/
theorem posSemidef_liftKernel {A : Matrix ι ι ℂ} (h : A.PosSemidef) :
    (liftKernel A).PosSemidef := by
  apply (RKHS.posSemidef_tfae (K := liftKernel A) |>.out 0 2).mpr
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    simp [liftKernel,star_smul,h.1.apply]
  · intro v
    have inner_eq (i j : ι) (a b : ℂ) :
        ⟪liftKernel A j i a,b⟫_ℂ = star a * A i j * b := by
      rw [liftKernel_apply, RCLike.inner_apply', map_mul]
      change star (A j i) * star a * b = _
      rw [h.1.apply]
      ring
    simp only [inner_eq, RCLike.re_eq_complex_re]
    exact (Complex.nonneg_iff.mp (h.2 v)).1

end Bidisc.Agler
#print axioms Bidisc.Agler.posSemidef_liftKernel
