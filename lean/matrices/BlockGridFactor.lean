import PhaseGridSound
open scoped BigOperators
namespace BidiscBohr.Certificate.FrozenPhase
open KernelMatrix
theorem axisEval_double (m : Nat) (x : Int) (f : Fin (m+m) → Int) :
    axisEval x f = axisEval x (fun i : Fin m => f (Fin.castAdd m i)) +
      x^m*axisEval x (fun i : Fin m => f (Fin.natAdd m i)) := by
  unfold axisEval
  rw [Fin.sum_univ_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.val_natAdd,pow_add]
  ring

theorem gridEval_double (m : Nat) (x y : Int) (f : Fin (m+m) → Fin (m+m) → Int) :
    gridEval x y f =
    gridEval x y (fun i j : Fin m => f (Fin.castAdd m i) (Fin.castAdd m j))+
    y^m*gridEval x y (fun i j : Fin m => f (Fin.castAdd m i) (Fin.natAdd m j))+
    x^m*gridEval x y (fun i j : Fin m => f (Fin.natAdd m i) (Fin.castAdd m j))+
    (x*y)^m*gridEval x y (fun i j : Fin m => f (Fin.natAdd m i) (Fin.natAdd m j)) := by
  unfold gridEval
  rw [axisEval_double m x]
  simp only [axisEval_double m y,axisEval_add,axisEval_mul,mul_pow]
  ring

theorem gridEval_fin_table (n : Nat) (x y : Int) (g : Nat → Nat → Int) :
    gridEval x y (fun i j : Fin n => g i j) =
    pack x (fun i => pack y (g i) n 0) n 0 := by
  unfold gridEval
  have h (i : Fin n) : axisEval y (fun j : Fin n => g i j)=pack y (g i) n 0 :=
    axisEval_fin_table y n (g i)
  simp only [h]
  exact axisEval_fin_table x n (fun i => pack y (g i) n 0)

theorem basis_realification_grid (cut m : Nat) (hm : m=66-cut) (x y : Int) (t : Basis) (imag : Bool) :
    basisGrid (m+m) cut true imag t x y =
      (if imag then x^m-y^m else 1+(x*y)^m) *
      pack x (fun i => pack y (fun j => basisEntry t (i+cut) (j+cut)) m 0) m 0 := by
  let f := fun i j : Fin (m+m) => realBasis cut true imag t i j
  let f₀ := fun i j : Fin m => basisEntry t (i+cut) (j+cut)
  have he : basisGrid (m+m) cut true imag t x y=gridEval x y f :=
    (gridEval_fin_table _ _ _ (realBasis cut true imag t)).symm
  have hp : gridEval x y f₀=pack x (fun i => pack y (fun j => basisEntry t (i+cut) (j+cut)) m 0) m 0 :=
    gridEval_fin_table _ _ _ (fun i j => basisEntry t (i+cut) (j+cut))
  have h00 : (fun i j : Fin m => f (Fin.castAdd m i) (Fin.castAdd m j)) =
      (fun i j => if imag then 0 else f₀ i j) := by
    funext i j; cases imag <;> simp [f,realBasis,f₀,←hm,i.isLt,j.isLt]
  have h01 : (fun i j : Fin m => f (Fin.castAdd m i) (Fin.natAdd m j)) =
      (fun i j => if imag then -f₀ i j else 0) := by
    funext i j; cases imag <;> simp [f,realBasis,f₀,←hm,i.isLt,j.isLt,Fin.val_natAdd]
  have h10 : (fun i j : Fin m => f (Fin.natAdd m i) (Fin.castAdd m j)) =
      (fun i j => if imag then f₀ i j else 0) := by
    funext i j; cases imag <;> simp [f,realBasis,f₀,←hm,i.isLt,j.isLt,Fin.val_natAdd]
  have h11 : (fun i j : Fin m => f (Fin.natAdd m i) (Fin.natAdd m j)) =
      (fun i j => if imag then 0 else f₀ i j) := by
    funext i j; cases imag <;> simp [f,realBasis,f₀,←hm,i.isLt,j.isLt,Fin.val_natAdd]
  rw [he,gridEval_double,←hp,h00,h01,h10,h11]
  have zmat : gridEval x y (fun _ _ : Fin m => 0)=0 := by simp [gridEval,axisEval]
  have nmat : gridEval x y (fun i j : Fin m => -(f₀ i j)) = -gridEval x y f₀ := by
    simp only [gridEval,axisEval,mul_neg,Finset.sum_neg_distrib]
  cases imag <;> simp only [Bool.false_eq_true,if_false,if_true,zmat,nmat] <;> ring
end BidiscBohr.Certificate.FrozenPhase
