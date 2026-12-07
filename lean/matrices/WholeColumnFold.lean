import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import PackedPolynomial

namespace BidiscBohr.Certificate.KernelMatrix

def npack (B : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,j => f j+B*npack B f n (j+1)

theorem npack_congr {p a b : ℕ} (h : Nat.ModEq p a b) (f : ℕ → ℕ) (n j : ℕ) :
    Nat.ModEq p (npack a f n j) (npack b f n j) := by
  induction n generalizing j with
  | zero => exact Nat.ModEq.refl _
  | succ n ih => exact (Nat.ModEq.refl (f j)).add (h.mul (ih _))

theorem two_radices_congr (B n : ℕ) (hB : 0 < B) :
    Nat.ModEq (B^n-1) (B^(n+1)) B := by
  have h : Nat.ModEq (B^n-1) 1 (B^n) :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hB)).mpr (dvd_refl _)
  simpa [pow_succ] using (h.symm.mul_right B)

theorem npack_le {B : ℕ} (hb : 0 < B) (f : ℕ → ℕ) (n j : ℕ)
    (h : ∀ i<n, f (j+i)<B) : npack B f n j < B^n := by
  induction n generalizing j with
  | zero => simp [npack]
  | succ n ih =>
    have hhead := h 0 (by omega)
    simp at hhead
    have ht := ih (j+1) (fun i hi => by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h (1+i) (by omega))
    rw [npack,pow_succ']
    calc
      _ < B+B*npack B f n (j+1) := Nat.add_lt_add_right hhead _
      _ = B*(npack B f n (j+1)+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ht

theorem npack_lt_mersenne {B : ℕ} {n : ℕ} (hn : 0<n) (hb : 0<B) (f : ℕ → ℕ)
    (h : ∀ i<n, f i+1 < B) : npack B f n 0 < B^n-1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have ht := npack_le hb f m 1 (fun i hi => by
    have h' := h (1+i) (by omega)
    omega)
  have hhead := h 0 (by omega)
  have hmul := Nat.mul_le_mul_left B ht
  rw [npack, pow_succ']
  change f 0 + B * npack B f m 1 < B * B^m - 1
  rw [Nat.mul_succ] at hmul
  omega

/-- Exact folding from the high radix B^(n+1) to B, using two guard
values in each radix digit. There is no modular collision in the low word. -/
theorem fold_high_column {B n : ℕ} (hn : 0<n) (hb : 0<B) (f : ℕ → ℕ)
    (h : ∀ i<n, f i+1 < B) :
    npack (B^(n+1)) f n 0 % (B^n-1) = npack B f n 0 := by
  have hc := npack_congr (two_radices_congr B n hb) f n 0
  exact Eq.trans (show npack (B^(n+1)) f n 0 % (B^n-1) = npack B f n 0 % (B^n-1) from hc)
    (Nat.mod_eq_of_lt (npack_lt_mersenne hn hb f h))

theorem npack_int (B : ℕ) (f : ℕ → ℕ) (n j : ℕ) :
    (npack B f n j : ℤ) = pack (B:ℤ) (fun i => (f i:ℤ)) n j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp only [npack,pack,Nat.cast_add,Nat.cast_mul,ih]

end BidiscBohr.Certificate.KernelMatrix
