import PolarNumericalClosure
import AxisStoredGap
import AxisNonlinear
import ADIndexed

open Finset Optim.BohrRadius
namespace BidiscBohr.SupportLayers
open Bohr135.Axis Bohr135.Axis.Input
noncomputable section

/-- Only the two underlying kernel replay resources remain in this
description of the terminal certificate. -/
def RawLeafData (i : ℕ) : Prop :=
  let row := rowAt i
  ∃ (grid : Grid) (ss : Raw.LayerStats),
    Valid row grid ∧ Raw.checkStats (rowOf row) grid ss ∧
    (row.gap:ℤ)≤Raw.gap Raw.refStats ss ∧
    (0<row.angle → Raw.nonlinear ss≤(row.nonlinear:ℤ))

theorem actual_leaf_data {i : ℕ} (data : RawLeafData i) (dif : Difference.RowDifference i)
    {θ : ℝ} (hθ : θ∈Original.angles) (hin : (parameter (rowAt i)).Inside (Bohr135.Sector.halfAngle θ))
    {r : ℝ} (hl : (lowerRadius:ℝ)≤r) (hu : r≤(upperRadius:ℝ)) : LeafBounds i θ r := by
  obtain ⟨grid,ss,hg,hs,hgap,herr⟩ := data
  let x := Bohr135.Sector.halfAngle θ
  have hbox := Bohr135.Sector.halfAngle_bounds hθ
  have ht : 2*Real.arctan x=θ := Original.angle_from_halfAngle hθ
  have hb := stored_gap _ _ _ hg hs x r hin hbox hl hu hgap
  rw [ht] at hb
  refine ⟨hb,?_⟩
  intro hz
  refine ⟨lowerModulus ss,fun d _ _ => le_max_left _ _,?_,
    nonlinear_upper _ _ _ hl hu (herr hz),?_⟩
  · intro d hd hn p hp
    have hsum := mem_antidiagonal.mp hp
    have h := lowerModulus_le _ _ _ hg hs x hin hbox.1 (by omega : d≤15) (by omega : p.1≤d)
    rw [ht,show d-p.1=p.2 by omega] at h
    simpa only [polarModelCoeff_eq_original] using h
  · have hd := dif hz hin hbox.1 ⟨hl,hu⟩
    rwa [ht] at hd

theorem terminal_of_registries (data : ∀ i, i<679 → RawLeafData i)
    (dif : ∀ i, i<679 → Difference.RowDifference i) : TerminalNumerics :=
  fun i hi _ hθ hin _ hl hu => actual_leaf_data (data i hi) (dif i hi) hθ hin hl hu

#print axioms actual_leaf_data
#print axioms terminal_of_registries
end
end BidiscBohr.SupportLayers
