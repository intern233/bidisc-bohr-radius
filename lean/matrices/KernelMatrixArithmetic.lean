import Init

/-! Integer-only checker with a transparent, kernel-reducible specification. -/
namespace BidiscBohr.Certificate.KernelMatrix
def isum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => isum f n + f n

def allUpTo (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => allUpTo p n && p n

def decode (rows : Array Nat) (bits i j : Nat) : Int :=
  (((rows[i]?.getD 0 >>> (bits*j)) % (2^bits) : Nat) : Int) - (2^(bits-1) : Int)

def residual (n : Nat) (scale : Int) (a b : Nat → Nat → Int) (i j : Nat) : Int :=
  scale^2 * a i j - isum (fun k => b i k * b j k) n

def rowsOK (n : Nat) (scale : Int) (a b : Nat → Nat → Int) : Bool :=
  let r := residual n scale a b
  allUpTo (fun i =>
    decide (isum (fun j => (Int.ofNat (r i j).natAbs)) n < 2 * r i i)) n

def symmetric (n : Nat) (a : Nat → Nat → Int) : Bool :=
  allUpTo (fun i => allUpTo (fun j => decide (a i j = a j i)) n) n

theorem allUpTo_spec (p : Nat → Bool) (n : Nat) :
    allUpTo p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allUpTo]
  | succ n ih =>
    simp only [allUpTo, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨ha, hb⟩ i hi
      by_cases h : i = n
      · simpa [h] using hb
      · exact ha i (by omega)
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

end BidiscBohr.Certificate.KernelMatrix
