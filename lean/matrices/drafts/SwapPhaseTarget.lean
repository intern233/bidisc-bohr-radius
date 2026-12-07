import RealFrozenShift
import SwapFrozenShift
open scoped BigOperators MatrixOrder ComplexOrder
namespace BidiscBohr.Certificate.Frozen
open Bohr135.Sector Bidisc.CoeffGram

theorem swap_eq (i j : Fin 66) : swap66 i=j ↔ i=swap66 j := by
  constructor
  · intro h
    simpa only [(swap_facts.1 _).1] using congrArg swap66 h
  · rintro rfl
    exact (swap_facts.1 _).1

def swapNZ (i : {v : Fin 66 // v≠0}) : {v : Fin 66 // v≠0} :=
  ⟨swap66 i.val,fun e => i.property ((swap_zero i.val).mp e)⟩

theorem E_swap (i j : Fin 66) : E00 (swap66 i) (swap66 j)=E00 i j := by
  have hz (x : Fin 66) : (0 : Fin 66) = swap66 x ↔ 0 = x := by
    rw [eq_comm, swap_zero, eq_comm]
  simp only [E00,Matrix.smul_apply,Matrix.single_apply,hz]

theorem obs_swap (f : Bool) (i j : Fin 66) : Obs f true (swap66 i) (swap66 j)=Obs f false i j := by
  simp only [Obs,Matrix.smul_apply,observationMatrix,Fin.sum_univ_two,Matrix.add_apply,
    Matrix.vecMulVec_apply,Pi.star_apply,observationColumn,swap_eq]
  congr 1
  rw [add_comm]
  rfl

theorem selector_swap (i j : {v : Fin 66 // v≠0}) :
    modeSelector activeMode (swapNZ i) (swapNZ j)=modeSelector activeMode i j := by
  have hs (v : {v : Fin 66 // v≠0}) (k : Fin 2) :
      activeMode k = swapNZ v ↔ swap66 (firstModes k) = v.val := by
    rw [Subtype.ext_iff]
    change firstModes k = swap66 v.val ↔ swap66 (firstModes k) = v.val
    rw [eq_comm, swap_eq, eq_comm]
  simp only [modeSelector,Fin.sum_univ_two,Matrix.add_apply,Matrix.single_apply,hs,Subtype.ext_iff]
  rw [add_comm]
  rfl

theorem swap_excl (hz : ZInvariant) (u : Fin 66 → ℂ) (h : Excl (fun i => u (swap66 i)) true) : Excl u false := by
  unfold Excl
  have h' := h.submatrix swap66
  convert h' using 1
  ext i j
  simp only [swappedShift hz,Matrix.submatrix_apply,Matrix.sub_apply,E_swap]

theorem swap_pred (hz : ZInvariant) (u : Fin 66 → ℂ) (f : Bool)
    (h : Pred (fun i => u (swap66 i)) f true) : Pred u f false := by
  unfold Pred
  have h' := h.submatrix swap66
  convert h' using 1
  ext i j
  simp only [swappedShift hz,Matrix.submatrix_apply,Matrix.sub_apply,obs_swap]

theorem swap_proj (hz : ZInvariant) (u : Fin 66 → ℂ) (h : Proj (fun i => u (swap66 i)) true) : Proj u false := by
  unfold Proj
  have h' := h.submatrix swapNZ
  convert h' using 1
  ext i j
  simp only [swappedShift hz,Matrix.submatrix_apply,Matrix.sub_apply,Matrix.smul_apply,selector_swap]
  rfl
end BidiscBohr.Certificate.Frozen
