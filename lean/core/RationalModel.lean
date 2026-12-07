import CoefficientDomination
import FormalReciprocal

/-! # Formal Taylor coefficients of the rational polar model

The real and imaginary parts below are coefficientwise parts of the Taylor
series in two holomorphic variables; the denominator has real coefficients.
-/

namespace BidiscBohr

noncomputable def scalarSeries (a : ℝ) : TwoVariableSeries :=
  PowerSeries.C (PowerSeries.C a)

noncomputable def firstVariable : TwoVariableSeries := PowerSeries.X
noncomputable def secondVariable : TwoVariableSeries := PowerSeries.C PowerSeries.X

noncomputable def seriesCoefficient (F : TwoVariableSeries) (j k : ℕ) : ℝ :=
  PowerSeries.coeff k (PowerSeries.coeff j F)

private theorem scalar_mul_coeff (a : ℝ) (F : TwoVariableSeries) (j k : ℕ) :
    seriesCoefficient (scalarSeries a * F) j k = a * seriesCoefficient F j k := by
  simp only [seriesCoefficient, scalarSeries, PowerSeries.coeff_C_mul]

private theorem firstVariable_coeff (c : ℝ) (j k : ℕ) :
    seriesCoefficient (firstVariable * inverseDenominatorSeries c) j k = firstShift c j k := by
  cases j <;> simp [seriesCoefficient, firstVariable, firstShift, PowerSeries.coeff_zero_X_mul,
    PowerSeries.coeff_succ_X_mul, inverseDenominatorSeries_coeff]

private theorem secondVariable_coeff (c : ℝ) (j k : ℕ) :
    seriesCoefficient (secondVariable * inverseDenominatorSeries c) j k = firstShift c k j := by
  cases k <;> simp [seriesCoefficient, secondVariable, firstShift, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_succ_X_mul, inverseDenominatorSeries_coeff,
    reciprocalCoeff_swap]

private theorem doubleVariable_coeff (c : ℝ) (j k : ℕ) :
    seriesCoefficient (secondVariable * (firstVariable * inverseDenominatorSeries c)) j k =
      doubleShift c j k := by
  cases j <;> cases k <;>
    simp [seriesCoefficient, firstVariable, secondVariable, doubleShift, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_succ_X_mul, inverseDenominatorSeries_coeff]

/-- The real numerator is ((c+u)z+(c-u)w)/2 - zw. -/
noncomputable def realNumerator (c u : ℝ) : TwoVariableSeries :=
  scalarSeries ((c+u)/2) * firstVariable + scalarSeries ((c-u)/2) * secondVariable -
    secondVariable * firstVariable

/-- The imaginary numerator is s sqrt(1-u²-q²) (z+w)/2. -/
noncomputable def imagNumerator (s u q : ℝ) : TwoVariableSeries :=
  scalarSeries (Real.sqrt (1-u^2-q^2) * s / 2) * (firstVariable+secondVariable)

private theorem coeff_add (F G : TwoVariableSeries) (j k : ℕ) :
    seriesCoefficient (F+G) j k = seriesCoefficient F j k + seriesCoefficient G j k := by
  simp [seriesCoefficient]
private theorem coeff_sub (F G : TwoVariableSeries) (j k : ℕ) :
    seriesCoefficient (F-G) j k = seriesCoefficient F j k - seriesCoefficient G j k := by
  simp [seriesCoefficient]

/-- Joining the two coefficientwise real series gives exactly the model coefficient
used in the pair and homogeneous-layer domination theorems. -/
theorem polarModelCoeff_of_rationalSeries (c s u q : ℝ) (j k : ℕ) :
    polarModelCoeff c s u q j k =
    ⟨seriesCoefficient (realNumerator c u * inverseDenominatorSeries c) j k,
      seriesCoefficient (imagNumerator s u q * inverseDenominatorSeries c) j k⟩ := by
  rw [polarModelCoeff_explicit]
  simp only [realNumerator, imagNumerator, sub_mul, add_mul, mul_add, mul_assoc, coeff_add,
    coeff_sub, scalar_mul_coeff, firstVariable_coeff, secondVariable_coeff, doubleVariable_coeff]

end BidiscBohr
