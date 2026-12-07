import RawDegreeInputs

namespace BidiscBohr.Certificate.Frozen
open BidiscBohr.Certificate.KernelMatrix

/-- Sentinel 66 means a variable shift left the total-degree-ten triangle. -/
def upFirst : Array Nat := #[1,3,4,6,7,8,10,11,12,13,15,16,17,18,19,21,22,23,24,25,26,28,29,30,31,32,33,34,36,37,38,39,40,41,42,43,45,46,47,48,49,50,51,52,53,55,56,57,58,59,60,61,62,63,64,66,66,66,66,66,66,66,66,66,66,66]
def upSecond : Array Nat := #[2,4,5,7,8,9,11,12,13,14,16,17,18,19,20,22,23,24,25,26,27,29,30,31,32,33,34,35,37,38,39,40,41,42,43,44,46,47,48,49,50,51,52,53,54,56,57,58,59,60,61,62,63,64,65,66,66,66,66,66,66,66,66,66,66,66]
def degrees : Array Nat := #[0,1,1,2,2,2,3,3,3,3,4,4,4,4,4,5,5,5,5,5,5,6,6,6,6,6,6,6,7,7,7,7,7,7,7,7,8,8,8,8,8,8,8,8,8,9,9,9,9,9,9,9,9,9,9,10,10,10,10,10,10,10,10,10,10,10]
def up (b : Bool) (i : Nat) : Nat :=
  ((if b then upFirst else upSecond)[i]?).getD 66
def degree (i : Nat) := degrees[i]?.getD 0
def rawDiff (b : Bool) (f : Nat → Nat → Int) (i j : Nat) : Int :=
  (if up b i < 66 ∧ up b j < 66 then f (up b i) (up b j) else 0) - f i j
def rawP (b : Bool) (k i j : Nat) : Int := (if b then pFirst else pSecond) k i j
def rawQ (b : Bool) (k i j : Nat) : Int := (if b then qFirst else qSecond) k i j

def cubeDen (k : Nat) : Nat := 281474976710656 * 13843^(degree (k+3))
def cubeNumer (b : Bool) (k i j : Nat) : Int :=
  let d := degree (k+3)
  if i < 66 then
    if j < 66 then 13843^d * rawP b k i j else 4192^d * rawDiff b (z k) i (j-66)
  else
    if j < 66 then 4192^d * rawDiff b (z k) j (i-66) else 13843^d * rawQ b k (i-66) (j-66)
def boundaryCheck (k : Nat) : Bool := allUpTo (fun j => decide (z k 0 j = 0 ∧
    z k j 0 = (if j=k+3 then 140737488355328 else 0))) 66

/-- The cleared numerator of Z₀ (denominator 13843 · 2⁴⁸). -/
def zBaseNumer (i j : Nat) : Int :=
  if i=0 ∧ j=0 then -140734806867031*13843
  else if (i=0 ∧ (j=1 ∨ j=2)) ∨ (j=0 ∧ (i=1 ∨ i=2)) then 4192*140737488355328
  else 13843*base i j
def baseNumer (b : Bool) (i j : Nat) : Int :=
  rawDiff b zBaseNumer i j - 13843*isum (fun k => rawP b k i j+rawQ b k i j) 63
end BidiscBohr.Certificate.Frozen
