import OriginalRowWords
namespace BidiscBohr.Certificate.Frozen
open KernelMatrix
def swapIndexNat : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 5
  | 4 => 4
  | 5 => 3
  | 6 => 9
  | 7 => 8
  | 8 => 7
  | 9 => 6
  | 10 => 14
  | 11 => 13
  | 12 => 12
  | 13 => 11
  | 14 => 10
  | 15 => 20
  | 16 => 19
  | 17 => 18
  | 18 => 17
  | 19 => 16
  | 20 => 15
  | 21 => 27
  | 22 => 26
  | 23 => 25
  | 24 => 24
  | 25 => 23
  | 26 => 22
  | 27 => 21
  | 28 => 35
  | 29 => 34
  | 30 => 33
  | 31 => 32
  | 32 => 31
  | 33 => 30
  | 34 => 29
  | 35 => 28
  | 36 => 44
  | 37 => 43
  | 38 => 42
  | 39 => 41
  | 40 => 40
  | 41 => 39
  | 42 => 38
  | 43 => 37
  | 44 => 36
  | 45 => 54
  | 46 => 53
  | 47 => 52
  | 48 => 51
  | 49 => 50
  | 50 => 49
  | 51 => 48
  | 52 => 47
  | 53 => 46
  | 54 => 45
  | 55 => 65
  | 56 => 64
  | 57 => 63
  | 58 => 62
  | 59 => 61
  | 60 => 60
  | 61 => 59
  | 62 => 58
  | 63 => 57
  | 64 => 56
  | 65 => 55
  | _ => 66
def swapModeNat (k : Nat) := if k=63 then 63 else swapIndexNat (k+3)-3
def modelRow (k i : Nat) : SourceWord :=
  if k=63 then ⟨48,baseRows[i]?.getD 0⟩ else zW k i
def modelRowMatch (k : Nat) (a b : Nat → SourceWord) := allUpTo (fun i => decide
  (a i=modelRow k i ∧ b i=modelRow (swapModeNat k) (swapIndexNat i))) 66
def permuteRowMatch (a b : SourceWord) := allUpTo (fun j =>
  decide (readWord a j=readWord b (swapIndexNat j))) 66
end BidiscBohr.Certificate.Frozen
