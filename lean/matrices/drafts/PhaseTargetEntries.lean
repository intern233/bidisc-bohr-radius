import PhaseRawRecipe
import FrozenPhaseGoal
import KernelMatrixSound
open scoped BigOperators MatrixOrder ComplexOrder ComplexConjugate
namespace BidiscBohr.Certificate.FrozenPhase
open KernelMatrix Bidisc.CoeffGram

def intMat (f : Nat → Nat → Int) := complexify (restrict 66 f)

theorem initial_table : intMat (basisEntry .initial)=Matrix.single 0 0 (1:ℂ) := by
  apply Matrix.ext
  intro i j
  change ((basisEntry .initial i j : ℤ):ℂ)=_
  simp only [basisEntry,Fin.val_eq_zero_iff,Matrix.single_apply,eq_comm]
  split_ifs <;> norm_num

private theorem obsCol_zero_of_ge3 (k : Fin 2) (c : ℂ) (x : Fin 66) (hx : 3 ≤ x.val) :
    observationColumn (0 : Fin 66) (firstModes k) c x = 0 := by
  have h0 : x ≠ (0 : Fin 66) := fun h => by subst h; simp at hx
  have hk : x ≠ firstModes k := by
    intro h; subst h; fin_cases k <;> simp [firstModes] at hx
  simp [observationColumn, h0, hk]

private theorem obsReal_zero_of_ge3_left {a b : ℕ} (ha : 3 ≤ a) :
    basisEntry .observationReal a b = 0 := by
  rcases a with (_|(_|(_|a))) <;> try omega
  rfl

private theorem obsImag_zero_of_ge3_left {a b : ℕ} (ha : 3 ≤ a) :
    basisEntry .observationImag a b = 0 := by
  rcases a with (_|(_|(_|a))) <;> try omega
  rfl

private theorem obsReal_zero_of_ge3_right {a b : ℕ} (hb : 3 ≤ b) :
    basisEntry .observationReal a b = 0 := by
  rcases b with (_|(_|(_|b))) <;> try omega
  rcases a with (_|(_|(_|a))) <;> rfl

private theorem obsImag_zero_of_ge3_right {a b : ℕ} (hb : 3 ≤ b) :
    basisEntry .observationImag a b = 0 := by
  rcases b with (_|(_|(_|b))) <;> try omega
  rcases a with (_|(_|(_|a))) <;> rfl

theorem observation_table :
    intMat (basisEntry .observationReal) + Complex.I • intMat (basisEntry .observationImag) =
      (10000:ℝ) • observationMatrix 0 firstModes (predictedRow false true) := by
  apply Matrix.ext
  intro i j
  change ((basisEntry .observationReal i j : ℤ):ℂ) + Complex.I*((basisEntry .observationImag i j : ℤ):ℂ) = (10000:ℝ) • _
  by_cases hi : i.val < 3
  · by_cases hj : j.val < 3
    · rcases i with ⟨i, hi'⟩
      rcases j with ⟨j, hj'⟩
      interval_cases i <;> interval_cases j <;>
        simp only [basisEntry, observationMatrix, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, observationColumn, Pi.star_apply, firstModes, predictedRow,
          orientedPrediction, Bool.false_eq_true, if_false, if_true, Fin.ext_iff, Fin.val_mk,
          Fin.val_zero, Fin.val_one] <;>
        apply Complex.ext <;>
        norm_num [predictedDiagonal, predictedOff, Complex.star_def, Complex.real_smul,
          Complex.mul_re, Complex.mul_im]
    · have hj3 : 3 ≤ j.val := by omega
      simp only [obsReal_zero_of_ge3_right hj3, obsImag_zero_of_ge3_right hj3,
        observationMatrix, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, obsCol_zero_of_ge3 _ _ j hj3, star_zero, mul_zero,
        Finset.sum_const_zero, smul_zero, Int.cast_zero, add_zero]
  · have hi3 : 3 ≤ i.val := by omega
    simp only [obsReal_zero_of_ge3_left hi3, obsImag_zero_of_ge3_left hi3,
      observationMatrix, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, obsCol_zero_of_ge3 _ _ i hi3, zero_mul,
      Finset.sum_const_zero, smul_zero, Int.cast_zero, mul_zero, add_zero]

def nzIndex (i : Fin 65) : {j : Fin 66 // j≠0} := ⟨⟨i.val+1,by omega⟩,by
  intro h; have hh := congrArg Fin.val h; simp at hh⟩
def nzEquiv : Fin 65 ≃ {j : Fin 66 // j≠0} where
  toFun := nzIndex
  invFun i := ⟨i.val.val-1,by have := i.val.isLt; omega⟩
  left_inv _ := by ext; simp [nzIndex]
  right_inv i := by
    apply Subtype.ext
    apply Fin.ext
    change i.val.val-1+1=i.val.val
    have h : i.val.val≠0 := fun e => i.property (Fin.val_eq_zero_iff.mp e)
    omega

theorem head_table : (complexify (restrict 65 (fun i j => basisEntry .head (i+1) (j+1)))) =
    (modeSelector activeMode).submatrix nzIndex nzIndex := by
  ext i j
  change ((basisEntry .head (i.val+1) (j.val+1):ℤ):ℂ)=_
  simp only [basisEntry,modeSelector,Fin.sum_univ_two,Matrix.submatrix_apply,Matrix.add_apply,
    Matrix.single_apply,activeMode,firstModes,nzIndex,Subtype.ext_iff,Fin.ext_iff]
  by_cases h1 : i.val=0 <;> by_cases h2 : i.val=1 <;> by_cases h3 : j.val=i.val <;>
    simp_all <;> omega
end BidiscBohr.Certificate.FrozenPhase
