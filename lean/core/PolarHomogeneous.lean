import PolarBloch
import Mathlib.Algebra.BigOperators.NatAntidiagonal

namespace Bohr135.Polar
open Finset BidiscBohr
noncomputable section
abbrev ArrayC := ℕ → ℕ → ℂ
def layer (f : ArrayC) (z w : ℂ) (n : ℕ) := ∑ p ∈ antidiagonal n, f p.1 p.2 *z^p.1*w^p.2
def left (f : ArrayC) : ArrayC | 0,_ => 0 | j+1,k => f j k
def down (f : ArrayC) : ArrayC | _,0 => 0 | j,k+1 => f j k
def inv (c : ℝ) (j k : ℕ) : ℂ := reciprocalCoeff c j k
def combine (A B : ℂ) (d : ArrayC) (j k : ℕ) : ℂ :=
  A*left d j k + B*down d j k - left (down d) j k

theorem layer_left (f : ArrayC) (z w : ℂ) (n : ℕ) :
    layer (left f) z w (n+1)=z*layer f z w n := by
  unfold layer
  rw [Finset.Nat.sum_antidiagonal_succ,mul_sum]
  simp only [left,zero_mul,zero_add,pow_succ]
  apply sum_congr rfl
  intro p _
  ring

theorem layer_down (f : ArrayC) (z w : ℂ) (n : ℕ) :
    layer (down f) z w (n+1)=w*layer f z w n := by
  unfold layer
  rw [Finset.Nat.sum_antidiagonal_succ',mul_sum]
  simp only [down,zero_mul,zero_add,pow_succ]
  apply sum_congr rfl
  intro p _
  ring

theorem layer_combine (A B : ℂ) (f : ArrayC) (z w : ℂ) (n : ℕ) :
    layer (combine A B f) z w (n+2)= (A*z+B*w)*layer f z w (n+1)-z*w*layer f z w n := by
  have h (m : ℕ) : layer (combine A B f) z w m =
      A*layer (left f) z w m+B*layer (down f) z w m-layer (left (down f)) z w m := by
    unfold layer combine
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    ring
  rw [h,layer_left,layer_down,layer_left,layer_down]
  ring

theorem inv_combine (c : ℝ) (j k : ℕ) (hn : 0<j+k) :
    inv c j k = combine c c (inv c) j k := by
  have ax (n : ℕ) : reciprocalCoeff c n 0=c^n := by cases n <;> simp [reciprocalCoeff]
  cases j <;> cases k <;> simp [inv,combine,left,down,reciprocalCoeff,ax,pow_succ',mul_add] at *

theorem inv_recurrence (c : ℝ) (z w : ℂ) (n : ℕ) :
    layer (inv c) z w (n+2)=(c:ℂ)*(z+w)*layer (inv c) z w (n+1)-z*w*layer (inv c) z w n := by
  rw [mul_add,← layer_combine]
  apply sum_congr rfl
  intro p hp
  have h : 0<p.1+p.2 := by have := mem_antidiagonal.mp hp; omega
  rw [inv_combine c _ _ h]

theorem inv_initial (c : ℝ) (z w : ℂ) :
    layer (inv c) z w 0=1 ∧ layer (inv c) z w 1=(c:ℂ)*(z+w) := by
  constructor
  · simp [layer,inv,reciprocalCoeff]
  · rw [show 1=0+1 by rfl]
    unfold layer
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp [inv,reciprocalCoeff,mul_add,add_comm]

theorem observed_combine (c s : ℝ) (a b : ℂ) (j k : ℕ) :
    observedCoeff c s a b j k=combine (numZ c s a b) (numW c s a b) (inv c) j k := by
  cases j <;> cases k <;> simp [observedCoeff,combine,inv,left,down,firstShift,doubleShift,reciprocalCoeff_swap c]

theorem observed_recurrence (c s : ℝ) (a b z w : ℂ) (n : ℕ) :
    layer (observedCoeff c s a b) z w (n+2)=(numZ c s a b*z+numW c s a b*w)*
      layer (inv c) z w (n+1)-z*w*layer (inv c) z w n := by
  rw [← layer_combine]
  apply sum_congr rfl
  intro p _
  rw [observed_combine]

theorem observed_one (c s : ℝ) (a b z w : ℂ) :
    layer (observedCoeff c s a b) z w 1=numZ c s a b*z+numW c s a b*w := by
  unfold layer
  rw [show 1=0+1 by rfl,Finset.Nat.sum_antidiagonal_succ]
  simp [observedCoeff,firstShift,doubleShift,reciprocalCoeff,add_comm]

#print axioms inv_recurrence
#print axioms observed_recurrence
end
end Bohr135.Polar
