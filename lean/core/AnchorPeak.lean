import PeakTangent
namespace BidiscBohr.Anchor
open Original

theorem peak_from_three_enclosures {l x u : ℝ}
    (hl : l ∈ coreAngles) (hx : x ∈ coreAngles) (hu : u ∈ coreAngles)
    (hL : 7/(4*(10:ℝ)^33) ≤ x-l) (hU : 7/(4*(10:ℝ)^33) ≤ u-x)
    (vl : |(10:ℝ)^80*phi lo l-99999999999999999999999999999999999999999999999999999999999991782511018853906882|≤200000)
    (vx : |(10:ℝ)^80*phi lo x-99999999999999999999999999999999999999999999999999999999999991799024744292404677|≤200000)
    (vu : |(10:ℝ)^80*phi lo u-99999999999999999999999999999999999999999999999999999999999991815393301618475251|≤200000) :
    phi lo x ≤ 1-6/(10:ℝ)^62 ∧
      (ConcaveOn ℝ coreAngles (phi lo) → DifferentiableAt ℝ (phi lo) x →
       |deriv (phi lo) x|≤1/(10:ℝ)^31) := by
  obtain ⟨h1,h2⟩ := abs_le.mp vl
  obtain ⟨h3,h4⟩ := abs_le.mp vx
  obtain ⟨h5,h6⟩ := abs_le.mp vu
  refine ⟨by linarith only [h4], ?_⟩
  intro hconc hdiff
  apply secants_bound_derivative hconc hl hx hu (by linarith only [hL])
    (by linarith only [hU]) hdiff
  · have hg := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 1/(10:ℝ)^31)
    linarith only [h1,h4,hg]
  · have hg := mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ 1/(10:ℝ)^31)
    linarith only [h4,h5,hg]

end BidiscBohr.Anchor
