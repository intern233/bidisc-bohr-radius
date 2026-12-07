import ScalarKernels
/-! Transport the Schur kernel decomposition (holomorphic in the first index)
to the normalized Herglotz identity (holomorphic in the second index). -/
noncomputable section
open scoped ComplexOrder
namespace Bidisc.Agler
variable {ι : Type*}

def scaled (A : Matrix ι ι ℂ) (d : ι → ℂ) : Matrix ι ι ℂ :=
  fun i j => star (d i) * A i j * d j

theorem scaled_posSemidef {A : Matrix ι ι ℂ} (h : A.PosSemidef) (d : ι → ℂ) :
    (scaled A d).PosSemidef := by
  classical
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [scaled,star_mul,star_star,h.1.apply]
    ring
  · intro x
    have support (i : ι) (hi : d i * x i ≠ 0) : i ∈ x.support :=
      Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hi)
    let y := Finsupp.onFinset x.support (fun i => d i * x i) support
    have e := h.2 y
    have inner_sum (i : ι) (a : ℂ) :
        y.sum (fun j b => star a * A i j * b) = ∑ j ∈ x.support, star a * A i j * (d j*x j) :=
      Finsupp.sum_onFinset _ _ _ _ (by simp)
    simp only [inner_sum] at e
    rw [show y.sum (fun i a => ∑ j ∈ x.support, star a * A i j * (d j*x j)) =
      ∑ i ∈ x.support, ∑ j ∈ x.support, star (d i*x i) * A i j * (d j*x j) from
        Finsupp.sum_onFinset _ _ _ _ (by simp)] at e
    convert e using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [scaled,star_mul]
    ring

/-- The Cayley transform produces two scalar positive kernels in Mathlib's
inner-product convention. It is enough to provide the pointwise polynomial
identity relating the Schur and Herglotz values. -/
theorem herglotz_kernels_of_schur (z w f H : ι → ℂ)
    (hC : ∀ i, f i * (H i + 1) = H i - 1)
    (A B : Matrix ι ι ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hS : ∀ i j, 1 - f i * star (f j) =
      (1 - z i * star (z j)) * A i j + (1 - w i * star (w j)) * B i j) :
    ∃ K L : Kernel ι, K.PosSemidef ∧ L.PosSemidef ∧ ∀ i j,
      star (H i) + H j = 2 * ((1 - star (z i) * z j) * K i j 1 +
        (1 - star (w i) * w j) * L i j 1) := by
  let d (i : ι) := (H i + 1) / 2
  refine ⟨liftKernel (scaled A.transpose d),liftKernel (scaled B.transpose d),
    posSemidef_liftKernel (scaled_posSemidef hA.transpose d),
    posSemidef_liftKernel (scaled_posSemidef hB.transpose d),?_⟩
  intro i j
  have hc : (star (H i) + 1) * star (f i) = star (H i) - 1 := by
    simpa only [star_mul,star_add,star_one,star_sub] using congrArg star (hC i)
  have scale : star (H i) + H j = 2 * (star (d i) * d j) * (1 - f j * star (f i)) := by
    simp only [d,star_div₀,star_add,star_one,star_ofNat]
    calc
      _ = ((star (H i)+1)*(H j+1) - (star (H i)-1)*(H j-1))/2 := by ring
      _ = _ := by rw [← hc, ← hC j]; ring
  rw [scale,hS j i]
  simp only [liftKernel_apply,mul_one,scaled,Matrix.transpose_apply]
  ring

end Bidisc.Agler
#print axioms Bidisc.Agler.herglotz_kernels_of_schur
