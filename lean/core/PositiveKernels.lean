import Lurking
import Mathlib.Analysis.InnerProductSpace.Reproducing

/-! Given the two positive kernels of the Agler decomposition, the Hilbert
space and the unitary are constructed rather than assumed. Kernel positivity
uses Mathlib's `Matrix.PosSemidef` on the arbitrary index type. -/
noncomputable section
namespace Bidisc.Agler
open scoped InnerProductSpace
variable {ι : Type*}

abbrev Kernel (ι : Type*) := Matrix ι ι (ℂ →L[ℂ] ℂ)

def feature (K : Kernel ι) [Fact K.PosSemidef] (i : ι) : RKHS.OfKernel K :=
  RKHS.kerFun (RKHS.OfKernel K) i 1

private theorem gram_feature (K : Kernel ι) [Fact K.PosSemidef] (i j : ι) :
    ⟪feature K i, feature K j⟫_ℂ = K i j 1 := by
  simp only [feature, RKHS.kerFun_inner, RKHS.kerFun_apply]
  rw [RKHS.OfKernel.kernel_ofKernel]
  simp

abbrev State (K L : Kernel ι) [Fact K.PosSemidef] [Fact L.PosSemidef] :=
  WithLp 2 (RKHS.OfKernel K × RKHS.OfKernel L)

def state (K L : Kernel ι) [Fact K.PosSemidef] [Fact L.PosSemidef] (i : ι) : State K L :=
  WithLp.toLp 2 (feature K i, feature L i)

def variableState (z w : ι → ℂ) (K L : Kernel ι) [Fact K.PosSemidef] [Fact L.PosSemidef]
    (i : ι) : State K L := WithLp.toLp 2 (z i • feature K i, w i • feature L i)

/-- A normalized Agler decomposition yields a single genuine unitary
realization on a doubled Hilbert space, simultaneously at all data points. -/
theorem unitary_of_positive_kernels (o : ι) (z w H : ι → ℂ)
    (K L : Kernel ι) [Fact K.PosSemidef] [Fact L.PosSemidef]
    (hz : z o = 0) (hw : w o = 0) (hH : H o = 1)
    (hk : ∀ i j, star (H i) + H j = 2 *
      ((1 - star (z i) * z j) * K i j 1 + (1 - star (w i) * w j) * L i j 1)) :
    ‖state K L o‖ = 1 ∧ (∀ i, H i + 1 = 2 * ⟪state K L o, state K L i⟫_ℂ) ∧
    ∃ U : WithLp 2 (State K L × State K L) ≃ₗᵢ[ℂ] WithLp 2 (State K L × State K L),
      ∀ i, U (WithLp.toLp 2 (variableState z w K L i, (0 : State K L))) =
        WithLp.toLp 2 (state K L i - state K L o, 0) := by
  apply Bidisc.Proof.unitary_from_herglotz_kernel o _ _ H _ hH
  · intro i j
    rw [hk]
    simp only [state, variableState, WithLp.prod_inner_apply,
      inner_smul_left, inner_smul_right, gram_feature]
    change 2 * (_ + _ - (z j * (star (z i) * _) + w j * (star (w i) * _))) = _
    ring
  · simp [variableState, hz, hw]

end Bidisc.Agler
#print axioms Bidisc.Agler.unitary_of_positive_kernels
