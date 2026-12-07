import Bootstrap
import BernsteinCover

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Bohr135.Sector
open Finset Bohr135.Bootstrap BidiscBohr.Bernstein

abbrev Pol := ℕ → ℤ
abbrev Family := ℕ → ℕ → Pol

structure Packet where
  inv : Family
  imag : Family
  upper : ℕ → ℕ → ℕ → ℕ

def q := (32 : ℕ)
def scale := (1000000000 : ℕ)

def triple (v0 v1 v2 : ℤ) : Pol
  | 0 => v0
  | 1 => v1
  | 2 => v2
  | _ => 0

def D (a b : ℕ) : Pol := triple ((q:ℤ)^2+(a:ℤ)^2)
  (2*((q:ℤ)^2 + (a:ℤ)*b)) ((q:ℤ)^2+(b:ℤ)^2)

def C (a b : ℕ) : Pol := triple ((q:ℤ)^2-(a:ℤ)^2)
  (2*((q:ℤ)^2 - (a:ℤ)*b)) ((q:ℤ)^2-(b:ℤ)^2)

def S (a b : ℕ) : Pol := triple (2*(q:ℤ)*a)
  (2*(q:ℤ)*((a:ℤ)+b)) (2*(q:ℤ)*b)

def adjacent (F : Family) (j k : ℕ) : Pol := fun h =>
  (if j=0 then 0 else F (j-1) k h) + (if k=0 then 0 else F j (k-1) h)

def cross (F : Family) (j k : ℕ) : Pol :=
  if j=0 ∨ k=0 then fun _ => 0 else F (j-1) (k-1)

def realNum (P : Packet) (j k : ℕ) : Pol := fun h => P.inv j k h-cross P.inv j k h

def recurrence (a b : ℕ) (P : Packet) (j k : ℕ) : Prop :=
  ∀ h : Fin 43,
    conv 2 40 (D a b) (P.inv j k) h + conv 2 40 (D a b) (cross P.inv j k) h =
      conv 2 40 (C a b) (adjacent P.inv j k) h ∧
    conv 2 40 (D a b) (P.imag j k) h = conv 2 40 (S a b) (adjacent P.inv j k) h

instance (a b : ℕ) (P : Packet) (j k : ℕ) : Decidable (recurrence a b P j k) :=
  inferInstanceAs (Decidable (∀ h : Fin 43, _ ∧ _))

def squared (P : Packet) (j k : ℕ) : Prop :=
  ∀ h : Fin 41,
    ((realNum P j k h).natAbs^2 + (P.imag j k h).natAbs^2) * scale^2 ≤
      (P.upper j k h)^2 * (P.inv 0 0 h).natAbs^2

instance (P : Packet) (j k : ℕ) : Decidable (squared P j k) :=
  inferInstanceAs (Decidable (∀ h : Fin 41, _ ≤ _))

def sumUpper (P : Packet) (h : ℕ) : ℚ :=
  ∑ n ∈ range 21, weightQ n * ((∑ j ∈ range (n+1), P.upper j (n-j) h) : ℕ) / scale

def maximumQ : ℚ := 1468731/10000000000000 + 1 - certificateQ - 84*radiusQ^21

structure Verified (a b : ℕ) (P : Packet) : Prop where
  denominator : ∀ h : Fin 41, 0 < P.inv 0 0 h
  recur : ∀ n : Fin 21, ∀ j : Fin (n.val+1), n.val ≠ 0 → recurrence a b P j (n-j.val)
  squares : ∀ n : Fin 21, ∀ j : Fin (n.val+1), squared P j (n-j.val)
  sums : ∀ h : Fin 41, sumUpper P h < maximumQ

end Bohr135.Sector
