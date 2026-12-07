import KernelMatrixSound
import PackedPolynomial
import Mathlib.Algebra.Order.Ring.Abs
open scoped BigOperators
namespace BidiscBohr.Certificate.KernelMatrix

def axisEval {n : ℕ} (b : ℤ) (f : Fin n → ℤ) : ℤ := ∑ i, b^i.val*f i
def gridEval {n : ℕ} (x y : ℤ) (f : Fin n → Fin n → ℤ) : ℤ :=
  axisEval x fun i => axisEval y (f i)

theorem axisEval_add {n : ℕ} (b : ℤ) (f g : Fin n → ℤ) :
    axisEval b (fun i => f i+g i) = axisEval b f+axisEval b g := by
  simp [axisEval,mul_add,Finset.sum_add_distrib]
theorem axisEval_sub {n : ℕ} (b : ℤ) (f g : Fin n → ℤ) :
    axisEval b (fun i => f i-g i) = axisEval b f-axisEval b g := by
  simp [axisEval,mul_sub,Finset.sum_sub_distrib]
theorem axisEval_mul {n : ℕ} (b c : ℤ) (f : Fin n → ℤ) :
    axisEval b (fun i => c*f i) = c*axisEval b f := by
  simp only [axisEval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  ring
theorem axisEval_sum {n m : ℕ} (b : ℤ) (f : Fin m → Fin n → ℤ) :
    axisEval b (fun i => ∑ k, f k i) = ∑ k,axisEval b (f k) := by
  simp only [axisEval,Finset.mul_sum]
  exact Finset.sum_comm
theorem axisEval_delta {n : ℕ} (b : ℤ) (i : Fin n) (c : Fin n → ℤ) :
    axisEval b (fun j => if j=i then c j else 0) = b^i.val*c i := by
  simp [axisEval,mul_ite]
theorem gridEval_rank {n : ℕ} (x y : ℤ) (f g : Fin n → ℤ) :
    gridEval x y (fun i j => f i*g j) = axisEval x f * axisEval y g := by
  simp only [gridEval,axisEval_mul]
  conv_lhs => enter [2,i]; rw [mul_comm]
  rw [axisEval_mul,mul_comm]
theorem gridEval_rhs {n : ℕ} (x y δ : ℤ) (b c : Fin n → Fin n → ℤ) :
    gridEval x y (fun i j => 2*(∑ k, b i k*b j k) +
      2*δ*(if i=j then 1 else 0) + (c i j+c j i)) =
    2*(∑ k,axisEval x (fun i => b i k)*axisEval y (fun j => b j k)) +
      2*δ*(∑ i : Fin n,x^i.val*y^i.val) +
      ∑ k : Fin n, (y^k.val*axisEval x (fun i => c i k) +
         x^k.val*axisEval y (fun i => c i k)) := by
  have hgram : gridEval x y (fun i j => ∑ k, b i k*b j k) =
      ∑ k,axisEval x (fun i => b i k)*axisEval y (fun j => b j k) := by
    simp only [gridEval,axisEval_sum,axisEval_mul]
    apply Finset.sum_congr rfl
    intro k _
    conv_lhs => enter [2,i]; rw [mul_comm]
    rw [axisEval_mul,mul_comm]
  have hdiag : gridEval x y (fun i j : Fin n => if i=j then (1:ℤ) else 0) =
      ∑ i : Fin n,x^i.val*y^i.val := by simp [gridEval,axisEval,mul_ite]
  have hc : gridEval x y c = ∑ k : Fin n,y^k.val*axisEval x (fun i => c i k) := by
    simp only [gridEval,axisEval,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [gridEval,axisEval_add,axisEval_mul] at hgram hdiag hc ⊢
  rw [hgram,hdiag,hc,Finset.sum_add_distrib]
  rfl

private theorem pack_bound_grid (B : ℤ) (hb : 0<B) (f : ℕ → ℤ) (n s : ℕ)
    (h : ∀ i<n, |f (s+i)|<B) : |pack B f n s|<B^n := by
  induction n generalizing s with
  | zero => simp [pack]
  | succ n ih =>
    have h₀ : |f s| ≤ B-1 := by have := h 0 (by omega); simp at this; omega
    have ht : |pack B f n (s+1)| ≤ B^n-1 := by
      have hh := ih (s+1) (fun i hi => by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h (1+i) (by omega))
      omega
    calc
      |pack B f (n+1) s| ≤ |f s|+B*|pack B f n (s+1)| := by simpa [pack,abs_mul,abs_of_pos hb] using abs_add_le (f s) (B*pack B f n (s+1))
      _ ≤ (B-1)+B*(B^n-1) := add_le_add h₀ (mul_le_mul_of_nonneg_left ht hb.le)
      _ < B^(n+1) := by rw [pow_succ]; linarith only [show (0:ℤ)<1 by decide]

def zeroExtend {n : ℕ} (f : Fin n → ℤ) (k : ℕ) : ℤ := if h:k<n then f ⟨k,h⟩ else 0

theorem axisEval_eq_pack {n : ℕ} (b : ℤ) (f : Fin n → ℤ) :
    axisEval b f = pack b (zeroExtend f) n 0 := by
  rw [pack_eq_sum, ←Fin.sum_univ_eq_sum_range]
  simp [zeroExtend,axisEval]

theorem axisEval_injective_zero {n : ℕ} (b : ℤ) (hb : 0<b) (f : Fin n → ℤ)
    (h : ∀ i, |f i|<b) (hz : axisEval b f = 0) (i : Fin n) : f i=0 := by
  rw [axisEval_eq_pack] at hz
  have he := packed_zero_implies_digits_zero b hb (zeroExtend f) n 0
    (by intro k hk; simpa [zeroExtend,hk] using h ⟨k,hk⟩) hz i.val i.isLt
  simpa [zeroExtend] using he

theorem gridEval_injective_zero {n : ℕ} (x y : ℤ) (hy : 0<y) (hxy : y^n≤x)
    (f : Fin n → Fin n → ℤ) (h : ∀ i j, |f i j|<y) (hz : gridEval x y f=0) (i j : Fin n) : f i j=0 := by
  have hp : ∀ i : Fin n, |axisEval y (f i)|<x := by
    intro k
    rw [axisEval_eq_pack]
    exact lt_of_lt_of_le (pack_bound_grid y hy _ _ _
      (by intro a ha; simpa [zeroExtend,ha] using h k ⟨a,ha⟩)) hxy
  exact axisEval_injective_zero y hy (f i) (h i)
    (axisEval_injective_zero x (lt_of_lt_of_le (pow_pos hy _) hxy) _ hp hz i) j

end BidiscBohr.Certificate.KernelMatrix
