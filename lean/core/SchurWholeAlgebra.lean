import WholeTensorAlgebra
open Finset Matrix
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.SchurCert.Whole

abbrev A {n : ℕ} := Matrix (Fin n) (Fin n) ℤ

theorem grid_mul {n : ℕ} (x y : ℤ) (a b : A (n:=n)) :
    gridEval x y (a*b) =
    ∑ k, axisEval x (fun i => a i k) * axisEval y (fun j => b k j) := by
  change gridEval x y (fun i j => ∑ k, a i k*b k j) = _
  simp only [gridEval,axisEval_sum,axisEval_mul]
  apply Finset.sum_congr rfl
  intro k _
  conv_lhs => enter [2,i]; rw [mul_comm]
  rw [axisEval_mul,mul_comm]

theorem grid_add {n : ℕ} (x y : ℤ) (a b : A (n:=n)) :
    gridEval x y (a+b) = gridEval x y a+gridEval x y b := by
  change gridEval x y (fun i j => a i j+b i j) = _
  simp only [gridEval,axisEval_add]

theorem grid_smul {n : ℕ} (x y s : ℤ) (a : A (n:=n)) :
    gridEval x y (s • a) = s*gridEval x y a := by
  change gridEval x y (fun i j => s*a i j) = _
  simp only [gridEval,axisEval_mul]

theorem grid_cols {n : ℕ} (x y : ℤ) (a : A (n:=n)) :
    gridEval x y a = ∑ k, y^k.val * axisEval x (fun i => a i k) := by
  simp only [gridEval,axisEval,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

def bounded {n : ℕ} (a : A (n:=n)) (c : ℤ) := ∀ i j, |a i j|≤c

theorem bound_add {n : ℕ} {a b : A (n:=n)} {c d : ℤ} (ha : bounded a c) (hb : bounded b d) :
    bounded (a+b) (c+d) := fun i j => (abs_add_le _ _).trans (add_le_add (ha i j) (hb i j))

theorem bound_smul {n : ℕ} {a : A (n:=n)} {b : ℤ} (s : ℤ) (ha : bounded a b) :
    bounded (s • a) (|s| * b) := by
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (ha _ _) (abs_nonneg _)

theorem bound_mul {n : ℕ} {a b : A (n:=n)} {c d : ℤ} (hc : 0≤c) (ha : bounded a c) (hb : bounded b d) :
    bounded (a*b) ((n:ℤ)*c*d) := by
  intro i j
  rw [Matrix.mul_apply]
  apply le_trans (Finset.abs_sum_le_sum_abs ..)
  have hb' := Finset.sum_le_sum (s:=Finset.univ) (fun k (_ : k ∈ Finset.univ) =>
    (abs_mul (a i k) (b k j)).le.trans (mul_le_mul (ha i k) (hb k j) (abs_nonneg _) hc))
  simpa [mul_assoc] using hb'

theorem eq_of_eval {n : ℕ} (x y : ℤ) (hy : 0<y) (hxy : y^n≤x)
    {a b : A (n:=n)} {c d : ℤ} (ha : bounded a c) (hb : bounded b d) (hs : c+d<y)
    (he : gridEval x y a=gridEval x y b) : a=b := by
  ext i j
  have hz : gridEval x y (fun i j => a i j-b i j)=0 := by
    simp only [gridEval,axisEval_sub] at he ⊢
    exact sub_eq_zero.mpr he
  apply sub_eq_zero.mp
  apply gridEval_injective_zero x y hy hxy _ _ hz i j
  intro i j
  calc
    |a i j-b i j| ≤ |a i j|+|b i j| := by simpa [sub_eq_add_neg] using abs_add_le (a i j) (-b i j)
    _ < y := (add_le_add (ha i j) (hb i j)).trans_lt hs

#print axioms eq_of_eval
end BidiscBohr.SchurCert.Whole
