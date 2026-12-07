import ReciprocalMinor
import Mathlib.RingTheory.PowerSeries.Basic

/-! The coefficient recurrence defines the actual inverse in the nested formal
power series ring ℝ⟦w⟧⟦z⟧. -/

namespace BidiscBohr

abbrev TwoVariableSeries := PowerSeries (PowerSeries ℝ)

noncomputable def inverseDenominatorSeries (c : ℝ) : TwoVariableSeries :=
  PowerSeries.mk (fun j => PowerSeries.mk (fun k => reciprocalCoeff c j k))

noncomputable def denominatorSeries (c : ℝ) : TwoVariableSeries :=
  let z : TwoVariableSeries := PowerSeries.X
  let w : TwoVariableSeries := PowerSeries.C PowerSeries.X
  let a : TwoVariableSeries := PowerSeries.C (PowerSeries.C c)
  1 - a*z - a*w + w*z

theorem inverseDenominatorSeries_coeff (c : ℝ) (j k : ℕ) :
    PowerSeries.coeff k (PowerSeries.coeff j (inverseDenominatorSeries c)) =
      reciprocalCoeff c j k := by simp [inverseDenominatorSeries]

theorem denominator_mul_inverseSeries (c : ℝ) :
    denominatorSeries c * inverseDenominatorSeries c = 1 := by
  let z : TwoVariableSeries := PowerSeries.X
  let w : TwoVariableSeries := PowerSeries.C PowerSeries.X
  let a : TwoVariableSeries := PowerSeries.C (PowerSeries.C c)
  let F := inverseDenominatorSeries c
  have expand : denominatorSeries c * F = F - a * (z * F) - a * (w * F) + w * (z * F) := by
    change (1-a*z-a*w+w*z)*F = _
    ring
  change denominatorSeries c * F = 1
  rw [expand]
  apply PowerSeries.ext
  intro j
  apply PowerSeries.ext
  intro k
  dsimp only [a,z,w,F]
  have haxis (m : ℕ) : reciprocalCoeff c m 0 = c^m := by cases m <;> rw [reciprocalCoeff]
  cases j <;> cases k <;>
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_one, Nat.succ_ne_zero,
      ↓reduceIte, mul_zero, map_zero, sub_zero, add_zero,
      inverseDenominatorSeries_coeff]
  all_goals simp only [haxis, reciprocalCoeff, pow_succ, pow_zero]
  all_goals ring

/-- The inverse is unique, so the recurrence coefficient is independent of
how the reciprocal of the denominator is defined. -/
theorem inverseDenominatorSeries_unique (c : ℝ) {G : TwoVariableSeries}
    (hG : denominatorSeries c * G = 1) : G = inverseDenominatorSeries c := by
  calc
    G = G * (denominatorSeries c * inverseDenominatorSeries c) := by
      rw [denominator_mul_inverseSeries, mul_one]
    _ = (denominatorSeries c * G) * inverseDenominatorSeries c := by ring
    _ = inverseDenominatorSeries c := by rw [hG, one_mul]

end BidiscBohr
