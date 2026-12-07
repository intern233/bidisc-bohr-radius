import FrozenPhaseGoal
import PhaseConjugation
import RawCubeLink
import UnitPhaseWindows
import ObservationOrientation
open scoped ComplexOrder ComplexConjugate MatrixOrder BigOperators
namespace BidiscBohr.Certificate.Frozen
open Bohr135.Sector Bidisc.CoeffGram Bands
noncomputable section

theorem real_dyadic (a : Nat → Nat → Int) (i j : Fin 66) : conj (dyadic a i j)=dyadic a i j := by
  simp [dyadic, Complex.conj_ofNat]
theorem real_baseCol (i : Fin 66) : conj (baseColumn packetRad packetB i)=baseColumn packetRad packetB i := by
  unfold baseColumn
  split_ifs <;> simp [Complex.conj_ofNat]
theorem real_base (i j : Fin 66) : conj (matrixBase i j)=matrixBase i j := by
  unfold matrixBase borderBase
  split_ifs <;> simp [real_baseCol,real_dyadic]
theorem real_mode (k : Fin 63) (i j : Fin 66) : conj (matrixMode k i j)=matrixMode k i j := by
  unfold matrixMode weighted
  rw [dyadic_mode_border]
  simp only [Matrix.smul_apply,smul_eq_mul,map_mul,Complex.conj_ofReal,modeUnweighted,real_dyadic]
theorem real_dual (u : Fin 66 → ℂ) (i j : Fin 66) :
    frozenDual (fun l => conj (u l)) i j=conj (frozenDual u i j) := by
  simp only [frozenDual,phaseDual,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,
    Matrix.conjTranspose_apply,smul_eq_mul,Complex.star_def,map_add,map_sum,map_mul,
    Complex.conj_conj,real_base,real_mode]
theorem reflect_shift (u : Fin 66 → ℂ) (b : Bool) :
    frozenShift (fun i => conj (u i)) b=entryConjugate (frozenShift u b) := by
  ext i j
  simp only [frozenShift,entryConjugate,shiftDual_successor,map_sub,real_dual]
  cases successorIndex b i <;> cases successorIndex b j <;> simp

def E00 : M66 := (2021/1000000000:ℝ) • Matrix.single 0 0 (1:ℂ)
def Obs (f b : Bool) : M66 := (2300:ℝ)⁻¹ • observationMatrix 0 firstModes (predictedRow f b)
def Pred (u : Fin 66 → ℂ) (f b : Bool) : Prop := (frozenShift u b-Obs f b).PosSemidef
def Excl (u : Fin 66 → ℂ) (b : Bool) : Prop := (frozenShift u b-E00).PosSemidef
def Proj (u : Fin 66 → ℂ) (b : Bool) : Prop :=
    ((frozenShift u b).submatrix ((↑) : {i : Fin 66 // i≠0} → Fin 66)
      ((↑) : {i : Fin 66 // i≠0} → Fin 66)-(7/2000:ℝ) • modeSelector activeMode).PosSemidef

theorem reentry_E (i j : Fin 66) : conj (E00 i j)=E00 i j := by
  simp only [E00,Matrix.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal,Matrix.single_apply]
  split_ifs <;> simp
theorem reentry_observation (b : Bool) (i j : Fin 66) :
    conj (Obs false b i j)=Obs true b i j := by
  simp [Obs,predictive_orientation,Complex.real_smul,Complex.conj_ofNat]
theorem reentry_proj (i j : {i : Fin 66 // i≠0}) :
    conj (modeSelector activeMode i j)=modeSelector activeMode i j := by
  simp only [modeSelector,Matrix.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.single_apply]
  split_ifs <;> simp

theorem reflect_excl (f : Bool) (u : Fin 66 → ℂ) (b : Bool)
    (h : Excl (fun i => oriented f (u i)) b) : Excl u b := by
  cases f with
  | false => exact h
  | true =>
    apply (show entryConjugate (frozenShift (fun i => oriented true (u i)) b-E00)=frozenShift u b-E00 by
      ext i j
      simp [oriented,reflect_shift,entryConjugate,reentry_E]) ▸ posSemidef_entryConjugate h

theorem reflect_pred (f : Bool) (u : Fin 66 → ℂ) (b : Bool)
    (h : Pred (fun i => oriented f (u i)) false b) : Pred u f b := by
  cases f with
  | false => exact h
  | true =>
    apply (show entryConjugate (frozenShift (fun i => oriented true (u i)) b-Obs false b)=frozenShift u b-Obs true b by
      ext i j
      simp [oriented,reflect_shift,entryConjugate,reentry_observation]) ▸ posSemidef_entryConjugate h

theorem reflect_proj (f : Bool) (u : Fin 66 → ℂ) (b : Bool)
    (h : Proj (fun i => oriented f (u i)) b) : Proj u b := by
  cases f with
  | false => exact h
  | true =>
    apply (show entryConjugate ((frozenShift (fun i => oriented true (u i)) b).submatrix
      ((↑) : {i : Fin 66 // i≠0} → Fin 66) ((↑) : {i : Fin 66 // i≠0} → Fin 66) -
      (7/2000:ℝ) • modeSelector activeMode) =
      (frozenShift u b).submatrix ((↑) : {i : Fin 66 // i≠0} → Fin 66)
      ((↑) : {i : Fin 66 // i≠0} → Fin 66) - (7/2000:ℝ) • modeSelector activeMode by
      ext i j
      simp only [entryConjugate,Matrix.sub_apply,Matrix.submatrix_apply,Matrix.smul_apply,
        Complex.real_smul,oriented,if_true,reflect_shift,map_sub,map_mul,Complex.conj_ofReal,
        Complex.conj_conj,reentry_proj]) ▸ posSemidef_entryConjugate h
end
end BidiscBohr.Certificate.Frozen
