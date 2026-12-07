import SectorControl

namespace BidiscBohr.RawSector
open Bohr135.Sector Bohr135.Bootstrap Finset

def rQ : ℚ := 15141/50000
def cap : ℚ := 999995/1000000
def wQ (n : ℕ) : ℚ := if n=0 then 0 else rQ ^ n
noncomputable def w (i : Term) : ℝ := (wQ i.1 : ℚ)

def controlSum (P : Packet) (h : ℕ) : ℚ :=
  ∑ n ∈ range 21, wQ n * ((∑ j ∈ range (n+1), P.upper j (n-j) h) : ℕ) / scale

def RawBounds (P : Packet) : Prop := ∀ h : Fin 41, controlSum P h ≤ cap
instance (P : Packet) : Decidable (RawBounds P) := inferInstanceAs (Decidable (∀ h : Fin 41, _ ≤ _))

end BidiscBohr.RawSector
