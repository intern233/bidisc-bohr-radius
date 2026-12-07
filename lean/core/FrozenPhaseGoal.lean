import FrozenDegreeTen
import ObservedCompression

namespace Bohr135.Sector
open Finset Bidisc.CoeffGram Bidisc.Agler BidiscBohr
open BidiscBohr.Certificate BidiscBohr.Certificate.Frozen
open Optim.BohrRadius Optim.BohrRadius.PositiveReal
open scoped ComplexOrder ComplexConjugate MatrixOrder InnerProductSpace
noncomputable section

abbrev frozenDual (u : Fin 66 → ℂ) := phaseDual matrixBase matrixMode u
abbrev frozenShift (u : Fin 66 → ℂ) (b : Bool) := shiftDual (Bidisc.CoeffGram.J b) (frozenDual u)

/-- The specific closed finite phase alternative required of the source matrices. -/
def FrozenPhaseAlternative (u : Fin 66 → ℂ) : Prop :=
  (∀ b, (frozenShift u b - (2021/1000000000:ℝ) • Matrix.single 0 0 (1:ℂ)).PosSemidef) ∨
  ∃ flip : Bool,
    (∀ b, (frozenShift u b - (2300:ℝ)⁻¹ • observationMatrix 0 firstModes (predictedRow flip b)).PosSemidef) ∧
    ∀ b, ((frozenShift u b).submatrix ((↑) : {i : Fin 66 // i≠0} → Fin 66)
      ((↑) : {i : Fin 66 // i≠0} → Fin 66) - (7/2000:ℝ) • modeSelector activeMode).PosSemidef

end
end Bohr135.Sector
