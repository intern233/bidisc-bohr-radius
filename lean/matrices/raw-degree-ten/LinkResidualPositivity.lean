import RawCubeLink
import RawBaseBorder
import KernelMatrixSound

open Matrix Finset
open scoped BigOperators ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.Frozen
open Bidisc.CoeffGram KernelMatrix

theorem matrixBase_clears : matrixBase = (1/13843:ℂ) • dyadic zBaseNumer := by
  ext i j
  have r := (original_base_border j.isLt).1
  have c := (original_base_border i.isLt).2
  by_cases hi : i=0 <;> by_cases hj : j=0
  · subst i; subst j
    norm_num [matrixBase,borderBase,baseColumn,packetB,dyadic,zBaseNumer,Matrix.smul_apply]
  · subst i
    have hj' : j.val≠0 := fun h => hj (Fin.val_eq_zero_iff.mp h)
    by_cases h1 : j=1
    · subst j
      norm_num [matrixBase,borderBase,baseColumn,packetRad,dyadic,zBaseNumer,lowIndex,
        Matrix.smul_apply,monomial,decodeNat] <;>
        norm_num [show (2:Fin 66)≠0 by decide,Complex.star_def,Complex.conj_ofNat]
    by_cases h2 : j=2
    · subst j
      norm_num [matrixBase,borderBase,baseColumn,packetRad,dyadic,zBaseNumer,lowIndex,
        Matrix.smul_apply,monomial,decodeNat] <;>
        norm_num [show (2:Fin 66)≠0 by decide,Complex.star_def,Complex.conj_ofNat]
    have h1' : j.val≠1 := fun h => h1 (Fin.ext h)
    have h2' : j.val≠2 := fun h => h2 (Fin.ext h)
    simp [matrixBase,borderBase,baseColumn,dyadic,zBaseNumer,lowIndex,Matrix.smul_apply,
      hj,hj',h1,h2,h1',h2',r]
  · subst j
    have hi' : i.val≠0 := fun h => hi (Fin.val_eq_zero_iff.mp h)
    by_cases h1 : i=1
    · subst i; norm_num [matrixBase,borderBase,baseColumn,packetRad,dyadic,zBaseNumer,lowIndex,
        Matrix.smul_apply,monomial,decodeNat] <;>
        norm_num [show (2:Fin 66)≠0 by decide,Complex.star_def,Complex.conj_ofNat]
    by_cases h2 : i=2
    · subst i; norm_num [matrixBase,borderBase,baseColumn,packetRad,dyadic,zBaseNumer,lowIndex,
        Matrix.smul_apply,monomial,decodeNat] <;>
        norm_num [show (2:Fin 66)≠0 by decide,Complex.star_def,Complex.conj_ofNat]
    have h1' : i.val≠1 := fun h => h1 (Fin.ext h)
    have h2' : i.val≠2 := fun h => h2 (Fin.ext h)
    simp [matrixBase,borderBase,baseColumn,dyadic,zBaseNumer,lowIndex,Matrix.smul_apply,
      hi,hi',h1,h2,h1',h2',c]
  · have hi' : i.val≠0 := fun h => hi (Fin.val_eq_zero_iff.mp h)
    have hj' : j.val≠0 := fun h => hj (Fin.val_eq_zero_iff.mp h)
    simp [matrixBase,borderBase,dyadic,zBaseNumer,Matrix.smul_apply,hi,hj,hi',hj']
    ring

theorem originalResidual_entry (b : Bool) (i j : Fin 66) :
    originalResidual b i j = (baseNumer b i j:ℂ)/(13843*281474976710656:ℂ) := by
  change (shiftLin (J b) matrixBase - ∑ k,(matrixP b k+matrixQ b k)) i j = _
  rw [matrixBase_clears,map_smul]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,Matrix.add_apply]
  change (1/13843:ℂ)*shiftDual (J b) (dyadic zBaseNumer) i j - _ = _
  rw [shift_dyadic]
  have he : (∑ k : Fin 63,(matrixP b k i j + matrixQ b k i j)) =
      (isum (fun k => rawP b k i j+rawQ b k i j) 63 : ℂ)/281474976710656 := by
    rw [isum_eq_range,← Fin.sum_univ_eq_sum_range]
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    cases b <;> simp [rawP,rawQ,matrixP,matrixQ,dyadic,add_div]
  rw [he]
  simp only [baseNumer, Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  ring

theorem transfer_to_original_residual (b : Bool) (f : Nat → Nat → Int) (den : Nat)
    (ht : ∀ i j, i<66 → j<66 → f i j = baseNumer b i j)
    (hd : den=3896458102605611008)
    (hpos : ((den:ℝ)⁻¹ • complexify (restrict 66 f)).PosDef) :
    (originalResidual b).PosDef := by
  convert hpos using 1
  ext i j
  rw [originalResidual_entry]
  change (baseNumer b i j:ℂ)/(13843*281474976710656:ℂ) = (den:ℝ)⁻¹ • ((f i j : ℤ):ℂ)
  rw [ht i j i.isLt j.isLt,hd]
  simp only [Complex.real_smul,Complex.ofReal_inv]
  norm_num
  ring

end BidiscBohr.Certificate.Frozen
