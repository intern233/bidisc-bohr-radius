import Mathlib.Algebra.Order.Ring.Abs
import PackedPolynomial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.TorusCertificate

/-- A separable integer polynomial term c X_i Y_j. -/
structure Atom where
  x : ℕ
  y : ℕ
  c : ℤ

def combine (T : List Atom) (X Y : ℕ → ℤ) : ℤ :=
  (T.map fun t => t.c * X t.x * Y t.y).sum

private theorem combine_nil (X Y : ℕ → ℤ) : combine [] X Y = 0 := rfl
private theorem combine_cons (t : Atom) (ts : List Atom) (X Y : ℕ → ℤ) :
    combine (t::ts) X Y = t.c*X t.x*Y t.y+combine ts X Y := rfl

private theorem pack_add (B : ℤ) (f g : ℕ → ℤ) (n s : ℕ) :
    pack B (fun i => f i+g i) n s = pack B f n s + pack B g n s := by
  induction n generalizing s with
  | zero => simp [pack]
  | succ n ih => simp only [pack,ih]; ring

private theorem pack_sub (B : ℤ) (f g : ℕ → ℤ) (n s : ℕ) :
    pack B (fun i => f i-g i) n s = pack B f n s - pack B g n s := by
  induction n generalizing s with
  | zero => simp [pack]
  | succ n ih => simp only [pack,ih]; ring

private theorem pack_scale (B a : ℤ) (f : ℕ → ℤ) (n s : ℕ) :
    pack B (fun i => a*f i) n s = a*pack B f n s := by
  induction n generalizing s with
  | zero => simp [pack]
  | succ n ih => simp only [pack,ih]; ring

private theorem pack_zero (B : ℤ) (n s : ℕ) : pack B (fun _ => 0) n s = 0 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [pack,ih]

theorem combine_pack (B C : ℤ) (T : List Atom) (X Y : ℕ → ℕ → ℤ) (m n : ℕ) :
    pack C (fun i => pack B (fun j => combine T (fun s => X s i) (fun s => Y s j)) n 0) m 0 =
    combine T (fun s => pack C (X s) m 0) (fun s => pack B (Y s) n 0) := by
  induction T with
  | nil => simp [combine_nil,pack_zero]
  | cons t ts ih =>
    simp only [combine_cons,pack_add,pack_scale]
    conv_lhs =>
      enter [1,2,i]
      rw [mul_right_comm]
    rw [pack_scale,ih]
    ring

private theorem pack_bound (B : ℤ) (hb : 0<B) (f : ℕ → ℤ) (n s : ℕ)
    (h : ∀ i<n, |f (s+i)|<B) : |pack B f n s|<B^n := by
  induction n generalizing s with
  | zero => simp [pack]
  | succ n ih =>
    have h₀ : |f s| ≤ B-1 := by have := h 0 (by omega); simp at this; omega
    have ht : |pack B f n (s+1)| ≤ B^n-1 := by
      have hh := ih (s+1) (fun i hi => by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (1+i) (by omega))
      omega
    calc
      |pack B f (n+1) s| ≤ |f s|+B*|pack B f n (s+1)| := by simpa [pack,abs_mul,abs_of_pos hb] using abs_add_le (f s) (B*pack B f n (s+1))
      _ ≤ (B-1)+B*(B^n-1) := add_le_add h₀ (mul_le_mul_of_nonneg_left ht hb.le)
      _ < B^(n+1) := by rw [pow_succ]; linarith only [show (0:ℤ)<1 by decide]

/-- Two nested signed-digit encodings recover every coefficient, even when
the submitted entries and the atom sum contain negative integers. -/
theorem tensor_sound {B : ℤ} (hb : 0<B) (T : List Atom) (X Y A : ℕ → ℕ → ℤ) (m n : ℕ)
    (hd : ∀ i<m, ∀ j<n, |A i j - combine T (fun s => X s i) (fun s => Y s j)| < B)
    (hp : pack (B^n) (fun i => pack B (A i) n 0) m 0 =
      combine T (fun s => pack (B^n) (X s) m 0) (fun s => pack B (Y s) n 0)) :
    ∀ i<m, ∀ j<n, A i j = combine T (fun s => X s i) (fun s => Y s j) := by
  let E (i j : ℕ) := A i j - combine T (fun s => X s i) (fun s => Y s j)
  have hz : pack (B^n) (fun i => pack B (E i) n 0) m 0 = 0 := by
    simp only [E,pack_sub,combine_pack,hp,sub_self]
  have ht (i : ℕ) (hi : i<m) : |pack B (E i) n 0|<B^n :=
    pack_bound B hb _ _ _ (by simpa [E] using hd i hi)
  have he := packed_zero_implies_digits_zero _ (pow_pos hb _) _ m 0 (by simpa using ht) hz
  intro i hi j hj
  have hh : ∀ k<n, |E i (0+k)|<B := by simpa [E] using hd i hi
  have hh' := packed_zero_implies_digits_zero B hb (E i) n 0 hh (by simpa using he i hi) j hj
  exact sub_eq_zero.mp (by simpa only [Nat.zero_add,E] using hh')
theorem combine_bound (T : List Atom) (X Y : ℕ → ℤ) (K L : ℤ) (hK : 0≤K) (hL : 0≤L)
    (hT : ∀ t∈T, |t.c|≤K ∧ |X t.x|≤L ∧ |Y t.y|≤L) :
    |combine T X Y| ≤ (T.length:ℤ)*(K*L*L) := by
  induction T with
  | nil => simp [combine_nil]
  | cons t ts ih =>
    have ht := hT t (by simp)
    have he := ih (fun s hs => hT s (by simp [hs]))
    have hb : |t.c*X t.x*Y t.y| ≤ K*L*L := by
      simp only [abs_mul]
      exact mul_le_mul (mul_le_mul ht.1 ht.2.1 (abs_nonneg _) hK) ht.2.2
        (abs_nonneg _) (mul_nonneg hK hL)
    simp only [combine_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ |t.c*X t.x*Y t.y|+|combine ts X Y| := abs_add_le _ _
      _ ≤ K*L*L+(ts.length:ℤ)*(K*L*L) := add_le_add hb he
      _ = _ := by ring

end BidiscBohr.TorusCertificate
