import WholeTensorAlgebra
import WholeColumnFold
import WideSound
import MaskedDigits
open scoped BigOperators
namespace BidiscBohr.Certificate.KernelMatrix

def ndigit (b z k : ℕ) : ℕ := z/b^k % b

theorem pack_biased {b : ℕ} (f : ℕ → ℕ) (o : ℤ) (n j : ℕ) :
    pack (b:ℤ) (fun i => (f i:ℤ)-o) n j =
    (npack b f n j:ℤ)-o*geo b n := by
  induction n generalizing j with
  | zero => simp [pack,npack,geo]
  | succ n ih => simp only [pack,npack,geo,ih,Nat.cast_add,Nat.cast_mul]; ring

theorem axisEval_npack (b : ℕ) (f : ℕ → ℕ) (o : ℤ) (n : ℕ) :
    axisEval (b:ℤ) (fun i : Fin n => (f i:ℤ)-o) =
      (npack b f n 0:ℤ)-o*geo b n := by
  have he := pack_biased (b:=b) f o n 0
  rw [pack_eq_sum,←Fin.sum_univ_eq_sum_range] at he
  simpa [axisEval] using he

theorem npack_ndigit (b z n : ℕ) : npack b (ndigit b z) n 0=z%b^n := by
  have he := pack_digits_aux b z 0 n 0
  have he' := npack_int b (ndigit b z) n 0
  simp only [pow_zero,Nat.div_one,sub_zero,zero_mul,ndigit] at he he'
  exact_mod_cast (he'.trans he)

theorem axisEval_digits (b z : ℕ) (o : ℤ) (n : ℕ) :
    axisEval (b:ℤ) (fun i : Fin n => (ndigit b z i:ℤ)-o) =
    ((z%b^n :ℕ):ℤ)-o*geo b n := by rw [axisEval_npack,npack_ndigit]

theorem column_evaluations {y n : ℕ} (hn : 0<n) (hy : 0<y) (z : ℕ) (o : ℤ)
    (hz : z<(y^(n+1))^n) (hd : ∀ i<n, ndigit (y^(n+1)) z i +1<y) :
    axisEval ((y^(n+1):ℕ):ℤ) (fun i : Fin n => (ndigit (y^(n+1)) z i:ℤ)-o) =
      (z:ℤ)-o*geo (y^(n+1):ℕ) n ∧
    axisEval (y:ℤ) (fun i : Fin n => (ndigit (y^(n+1)) z i:ℤ)-o) =
      ((z%(y^n-1):ℕ):ℤ)-o*geo y n := by
  constructor
  · rw [axisEval_digits,Nat.mod_eq_of_lt hz]
  · rw [axisEval_npack]
    have he := fold_high_column hn hy _ hd
    rw [npack_ndigit,Nat.mod_eq_of_lt hz] at he
    rw [he]

def wholeTable (x y z : ℕ) (ao : ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
    fun i j => (ndigit y (ndigit x z i) j:ℤ)-ao

theorem gridEval_wholeTable (x y z : ℕ) (ao : ℤ) (n : ℕ)
    (hz : z<x^n) (hr : ∀ i : Fin n, ndigit x z i < y^n) :
    gridEval (x:ℤ) (y:ℤ) (wholeTable x y z ao n) =
    (z:ℤ)-ao*geo y n*geo x n := by
  change axisEval (x:ℤ) (fun i : Fin n => axisEval (y:ℤ)
    (fun j : Fin n => (ndigit y (ndigit x z i) j:ℤ)-ao))=_
  simp only [axisEval_digits,fun i => Nat.mod_eq_of_lt (hr i)]
  rw [Nat.mod_eq_of_lt hz]

theorem masked_digit_bound {w h n i z : ℕ} (hh : h<2^w) (hi : i<n)
    (hc : z &&& repeatedDigit (2^w) h n=z) : ndigit (2^w) z i ≤ h := by
  simpa only [ndigit,Nat.shiftRight_eq_div_pow,pow_mul] using masked_digit_le hh hi hc

end BidiscBohr.Certificate.KernelMatrix
