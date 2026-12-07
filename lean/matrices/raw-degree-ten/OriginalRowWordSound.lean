import OriginalRowWords
import KernelMatrixSound
import Mathlib.Tactic.FinCases
namespace BidiscBohr.Certificate.Frozen
theorem pFirst_read (k : Fin 63) (i j : Nat) : readWord (pFirstW k i) j=pFirst k i j := by
  fin_cases k <;> rfl
theorem pSecond_read (k : Fin 63) (i j : Nat) : readWord (pSecondW k i) j=pSecond k i j := by
  fin_cases k <;> rfl
theorem qFirst_read (k : Fin 63) (i j : Nat) : readWord (qFirstW k i) j=qFirst k i j := by
  fin_cases k <;> rfl
theorem qSecond_read (k : Fin 63) (i j : Nat) : readWord (qSecondW k i) j=qSecond k i j := by
  fin_cases k <;> rfl
theorem z_read (k : Fin 63) (i j : Nat) : readWord (zW k i) j=z k i j := by
  fin_cases k <;> rfl
theorem rawP_read (b : Bool) (k : Fin 63) (i j : Nat) : readWord (pWord b k i) j=rawP b k i j := by
  cases b
  · exact pSecond_read k i j
  · exact pFirst_read k i j
theorem rawQ_read (b : Bool) (k : Fin 63) (i j : Nat) : readWord (qWord b k i) j=rawQ b k i j := by
  cases b
  · exact qSecond_read k i j
  · exact qFirst_read k i j
end BidiscBohr.Certificate.Frozen
