import StructuredDegreeTen
import RawDegreeInputs

open Matrix Finset
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.Frozen
open Bidisc.CoeffGram Optim.BohrRadius PositiveReal
noncomputable section

/-- All numbers are the dyadic rationals encoded in the original submission. -/
def dyadic (f : Nat → Nat → Int) : M66 := fun i j => (f i j : ℂ) / 281474976710656
def matrixBase : M66 := borderBase (dyadic base) packetRad packetB
def modeUnweighted (k : Fin 63) : M66 := dyadic (z k)
def matrixMode (k : Fin 63) : M66 := weighted packetRad modeUnweighted k
def matrixP (b : Bool) (k : Fin 63) : M66 := dyadic (fun i j => (if b then pFirst else pSecond) k i j)
def matrixQ (b : Bool) (k : Fin 63) : M66 := dyadic (fun i j => (if b then qFirst else qSecond) k i j)
def originalResidual (b : Bool) : M66 :=
  shiftDual (J b) matrixBase - ∑ k, (matrixP b k+matrixQ b k)
def originalCube (b : Bool) (k : Fin 63) :
    Matrix (Fin 66 ⊕ Fin 66) (Fin 66 ⊕ Fin 66) ℂ :=
  Matrix.fromBlocks (matrixP b k) (shiftDual (J b) (matrixMode k))
    (shiftDual (J b) (matrixMode k)).conjTranspose (matrixQ b k)

/-- The only premises concerning certificate arithmetic are now exactly 128
specific positivity statements about the submitted dyadic integer arrays. -/
theorem concrete_degree_ten_estimate {H : ℂ × ℂ → ℂ} {a : ℕ → ℕ → ℂ}
    (hH : Normalized H) (ha : HasBidiscCoefficients H a)
    (hr : ∀ b, (originalResidual b).PosSemidef)
    (hc : ∀ b k, (originalCube b k).PosSemidef) :
    (∑ i : Fin 66, if i=0 then 0 else packetRad i * ‖a (monomial i).1 (monomial i).2‖) ≤ packetB :=
  degree_ten_bound_of_128_blocks hH ha (dyadic base) modeUnweighted matrixP matrixQ hr hc

#print axioms concrete_degree_ten_estimate
end
end BidiscBohr.Certificate.Frozen
