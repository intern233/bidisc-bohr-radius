import ADBound
import AxisIndexed
namespace Bohr135.Axis.Difference
open BidiscBohr SC Raw.Difference

def RowDifference (i : ℕ) : Prop := 0<(Input.rowAt i).angle → ∀ {x ρ : ℝ},
  (Input.parameter (Input.rowAt i)).Inside x → 0≤x →
    (lowerRadius:ℝ)≤ρ ∧ ρ≤(upperRadius:ℝ) →
    discrepancy (2*Real.arctan x) referenceAngle ρ ≤ ((toQ (Input.rowAt i).matrix:ℚ):ℝ)

theorem rowDifference_hard {i : ℕ} {G : Input.Grid} {w : Witness}
    (hg : Raw.Valid (toRaw (Input.rowAt i)) G)
    (hw : Checked (toRaw (Input.rowAt i)) G w)
    (hn : wt w CRef.tab ≤ ((Input.rowAt i).matrix:ℤ)) : RowDifference i :=
  fun _ _ _ hx h0 hρ => row_D_of_checked (Input.from_raw _ _ hg) hw hn hx h0 hρ

theorem rowDifference_easy {i : ℕ} (h : (Input.rowAt i).angle=0) : RowDifference i := by
  intro ha
  omega
end Bohr135.Axis.Difference
