import ObservationMass
open scoped BigOperators ComplexConjugate
namespace Bohr135.Sector
open Bidisc.CoeffGram

theorem predictive_orientation (b : Bool) (i j : Fin 66) :
    conj (observationMatrix 0 firstModes (predictedRow false b) i j) =
      observationMatrix 0 firstModes (predictedRow true b) i j := by
  simp only [observationMatrix, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    map_sum, map_mul, Complex.star_def, Complex.conj_conj]
  apply Finset.sum_congr rfl
  intro k _
  have hc (x : Fin 66) :
      conj (observationColumn 0 (firstModes k) (predictedRow false b k) x) =
        observationColumn 0 (firstModes k) (predictedRow true b k) x := by
    simp only [observationColumn, predictedRow, orientedPrediction, Bool.false_eq_true, if_false,
      if_true, Complex.star_def]
    split_ifs <;> simp
  rw [hc i, ← hc j, Complex.conj_conj]

end Bohr135.Sector
