import FiniteCone
import Mathlib.Analysis.Matrix.PosDef

open scoped ComplexOrder ComplexConjugate BigOperators
namespace Bidisc.KernelCompactness
open Matrix Bidisc.FiniteAgler
noncomputable section
variable {ι : Type*}

/-- The 2-by-2 principal minors bound every entry even for kernels on an
infinite index set. The estimate by the sum of the diagonal terms avoids
choosing square roots in the compact product. -/
theorem entry_le_diagonal {P : Matrix ι ι ℂ} (hp : P.PosSemidef) (i j : ι) :
    ‖P i j‖ ≤ (P i i).re + (P j j).re := by
  let e : Fin 2 → ι := ![i,j]
  have hdet := (hp.submatrix e).det_nonneg
  rw [Matrix.det_fin_two] at hdet
  change 0 ≤ P i i * P j j - P i j * P j i at hdet
  have hs : P j i = conj (P i j) := (hp.1.apply j i).symm
  rw [hs,Complex.mul_conj] at hdet
  have h := (Complex.nonneg_iff.mp hdet).1
  obtain ⟨hi, hii⟩ := Complex.nonneg_iff.mp (hp.diag_nonneg (i:=i))
  obtain ⟨hj, hjj⟩ := Complex.nonneg_iff.mp (hp.diag_nonneg (i:=j))
  simp only [Complex.sub_re, Complex.mul_re, ← hii,zero_mul,sub_zero,Complex.ofReal_re,
    ← Complex.sq_norm] at h
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg hi hj)).mp
  nlinarith [mul_nonneg hi hj,sq_nonneg (P i i).re,sq_nonneg (P j j).re]

def entryCap (z w : ι → ℂ) (i : ι) : ℝ := (1-‖z i‖^2)⁻¹ + (1-‖w i‖^2)⁻¹

private theorem radius_pos {x : ℂ} (h : ‖x‖<1) : 0 < 1-‖x‖^2 := by nlinarith [norm_nonneg x]

theorem entryCap_nonneg {z w : ι → ℂ} (hz : ∀ i, ‖z i‖<1) (hw : ∀ i, ‖w i‖<1) (i : ι) :
    0 ≤ entryCap z w i :=
  add_nonneg (inv_nonneg.mpr (radius_pos (hz i)).le) (inv_nonneg.mpr (radius_pos (hw i)).le)

private theorem weight_diag' (z : ι → ℂ) (i : ι) : coordWeight z i i = ((1-‖z i‖^2:ℝ):ℂ) := by
  simp [coordWeight,Complex.mul_conj,Complex.sq_norm]

/-- Diagonal control follows from the original interpolation identity of the
Schur kernels. Neither a point-uniform gap nor a bound on the number of
interpolation nodes is required. -/
theorem schur_entry_bound {z w f : ι → ℂ} (hz : ∀ i, ‖z i‖<1) (hw : ∀ i, ‖w i‖<1)
    {K L : Matrix ι ι ℂ} (hK : K.PosSemidef) (hL : L.PosSemidef)
    (he : ∀ i, coordWeight z i i * K i i + coordWeight w i i * L i i = coordWeight f i i) :
    ∀ i j, ‖K i j‖ ≤ entryCap z w i + entryCap z w j ∧
      ‖L i j‖ ≤ entryCap z w i + entryCap z w j := by
  have diag (i : ι) : (K i i).re ≤ entryCap z w i ∧ (L i i).re ≤ entryCap z w i := by
    have h := congrArg Complex.re (he i)
    simp only [weight_diag', Complex.add_re, Complex.re_ofReal_mul,Complex.ofReal_re] at h
    have Hk := (Complex.nonneg_iff.mp (hK.diag_nonneg (i:=i))).1
    have Hl := (Complex.nonneg_iff.mp (hL.diag_nonneg (i:=i))).1
    have d1 := radius_pos (hz i)
    have d2 := radius_pos (hw i)
    have a : (K i i).re ≤ 1 / (1-‖z i‖^2) := by
      apply (le_div_iff₀ d1).2
      nlinarith only [h,mul_nonneg d2.le Hl,sq_nonneg ‖f i‖]
    have b : (L i i).re ≤ 1 / (1-‖w i‖^2) := by
      apply (le_div_iff₀ d2).2
      nlinarith only [h,mul_nonneg d1.le Hk,sq_nonneg ‖f i‖]
    simp only [one_div] at a b
    exact ⟨a.trans (le_add_of_nonneg_right (inv_nonneg.mpr d2.le)),
      b.trans (le_add_of_nonneg_left (inv_nonneg.mpr d1.le))⟩
  exact fun i j => ⟨(entry_le_diagonal hK i j).trans (add_le_add (diag i).1 (diag j).1),
    (entry_le_diagonal hL i j).trans (add_le_add (diag i).2 (diag j).2)⟩

end
end Bidisc.KernelCompactness
