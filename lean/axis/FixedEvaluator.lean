import FixedInterval

namespace Bohr135.Axis.Fixed
open Bohr135.Axis

def plus (A B : Fixed) : Fixed := ⟨A.lo+B.lo,A.hi+B.hi⟩
def minus (A B : Fixed) : Fixed := ⟨A.lo-B.hi,A.hi-B.lo⟩
def neg (A : Fixed) : Fixed := ⟨-A.hi,-A.lo⟩
def down (n d : ℤ) := n/d
def up (n d : ℤ) := -(-n/d)
def times (A B : Fixed) : Fixed :=
  let a := A.lo*B.lo
  let b := A.hi*B.lo
  let c := A.lo*B.hi
  let d := A.hi*B.hi
  ⟨down (min (min a b) (min c d)) S, up (max (max a b) (max c d)) S⟩
def inv (A : Fixed) : Fixed := ⟨down (S^2) A.hi, up (S^2) A.lo⟩
def rootDown (n : ℤ) := (n.toNat.sqrt:ℤ)
def rootUp (n : ℤ) := let u := rootDown n; if u^2<n then u+1 else u
def root (A : Fixed) : Fixed := ⟨rootDown (S*A.lo),rootUp (S*A.hi)⟩
def halve (A : Fixed) : Fixed := ⟨down A.lo 2,up A.hi 2⟩
def point (n : ℤ) : Fixed := ⟨n*S,n*S⟩
def intersection (A B : Fixed) := (⟨max A.lo B.lo,min A.hi B.hi⟩:Fixed)
def abs (A : Fixed) : Fixed := ⟨max 0 (max (-A.hi) A.lo),max (-A.lo) A.hi⟩
def sqr (A : Fixed) : Fixed :=
  let a := abs A
  ⟨down (a.lo^2) S,up (a.hi^2) S⟩
def maximum (A B : Fixed) : Fixed := ⟨max A.lo B.lo,max A.hi B.hi⟩
def minimum (A B : Fixed) : Fixed := ⟨min A.lo B.lo,min A.hi B.hi⟩

theorem down_le {d : ℤ} (hd : d≠0) (n : ℤ) : down n d*d≤n := Int.ediv_mul_le _ hd
theorem le_up {d : ℤ} (hd : d≠0) (n : ℤ) : n≤up n d*d := by
  have h := down_le hd (-n)
  unfold up down at *
  linarith

theorem times_ok (A B : Fixed) : GoodMul A B (times A B) := by
  let a := A.lo*B.lo
  let b := A.hi*B.lo
  let c := A.lo*B.hi
  let d := A.hi*B.hi
  have hS : S≠0 := by decide
  have hl := down_le hS (min (min a b) (min c d))
  have hh := le_up hS (max (max a b) (max c d))
  exact ⟨⟨hl.trans ((min_le_left _ _).trans (min_le_left _ _)),
             ((le_max_left _ _).trans (le_max_left _ _)).trans hh⟩,
        ⟨hl.trans ((min_le_left _ _).trans (min_le_right _ _)),
             ((le_max_right _ _).trans (le_max_left _ _)).trans hh⟩,
        ⟨hl.trans ((min_le_right _ _).trans (min_le_left _ _)),
             ((le_max_left _ _).trans (le_max_right _ _)).trans hh⟩,
        ⟨hl.trans ((min_le_right _ _).trans (min_le_right _ _)),
             ((le_max_right _ _).trans (le_max_right _ _)).trans hh⟩⟩

theorem inv_ok (A : Fixed) (h : 0<A.lo) (hh : A.lo≤A.hi) : GoodRecip A (inv A) :=
  ⟨h,down_le (h.trans_le hh).ne' _,le_up h.ne' _⟩

theorem root_ok (A : Fixed) (hl : 0≤A.lo) (hh : 0≤A.hi) : GoodSqrt A (root A) := by
  have lo (n : ℤ) (hn : 0≤n) : (rootDown n)^2≤n := by
    have h : (n.toNat.sqrt:ℤ)*(n.toNat.sqrt:ℤ)≤(n.toNat:ℤ) := by exact_mod_cast Nat.sqrt_le n.toNat
    rw [Int.toNat_of_nonneg hn] at h
    simpa [rootDown,sq] using h
  have hi (n : ℤ) (hn : 0≤n) : n≤(rootUp n)^2 := by
    by_cases hc : (rootDown n)^2<n
    · simp only [rootUp,hc,if_true]
      have h := Nat.lt_succ_sqrt n.toNat
      have hh' : (n.toNat:ℤ) < ((n.toNat.sqrt:ℤ)+1)*((n.toNat.sqrt:ℤ)+1) := by exact_mod_cast h
      rw [Int.toNat_of_nonneg hn] at hh'
      exact by simpa [rootDown,sq] using hh'.le
    · simpa only [rootUp,hc,if_false] using (le_of_not_gt hc)
  have h₀ : 0≤S := by decide
  refine ⟨?_,Or.inr (lo _ (mul_nonneg h₀ hl)),hi _ (mul_nonneg h₀ hh)⟩
  dsimp [root,rootUp,rootDown]
  split_ifs <;> positivity

#print axioms times_ok
#print axioms inv_ok
#print axioms root_ok
end Bohr135.Axis.Fixed
