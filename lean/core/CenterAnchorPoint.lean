import CenterAnchorIndex
import AnchorSeries
import LocalAngle
namespace BidiscBohr.Anchor.Center
open BidiscBohr.Original

noncomputable def t : ℝ := (tnum:ℝ)/tden
noncomputable def angle : ℝ := 2*Real.arctan t

theorem in_core : angle ∈ coreAngles :=
  core_of_parameter (by constructor <;> norm_num [t,tnum,tden])
theorem in_angles : angle ∈ angles := by
  obtain ⟨hl,hu⟩ := in_core
  change 5/8≤angle at hl
  change angle≤3/4 at hu
  change 0≤angle ∧ angle≤Real.pi/2
  constructor <;> linarith only [hl,hu,Real.two_le_pi]

theorem enclosure_of_row_proofs (h : ∀ n≤160, rowOK par rows n = true)
    (ht : (List.range 161).foldl (fun z n => z+rowSum rows n) 0 = total) :
    |(10:ℝ)^80*phi lo angle-(total:ℝ)|≤200000 := by
  apply series_enclosure par rows total angle lo endpoints_ordered.1 (by norm_num [lo,lowerNumerator]) in_angles
  · rw [angle,(double_arctan_coordinates t).1]
    norm_num [par,t,tnum,tden,lo,lowerNumerator]
  · rw [angle,(double_arctan_coordinates t).2]
    norm_num [par,t,tnum,tden,lo,lowerNumerator]
  · norm_num [par,lo,lowerNumerator]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact h
  · exact ht
end BidiscBohr.Anchor.Center
