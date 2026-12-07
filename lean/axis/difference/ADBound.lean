import ADMoments
import ADLeafRef
import AxisReference
namespace Bohr135.Axis.Difference
open BidiscBohr SC Raw.Difference

theorem row_D_of_checked {r : Row} {G : Input.Grid} {w : Witness}
    (hg : Input.Valid r G) (hw : Checked (toRaw r) G w) (hnum : wt w CRef.tab ≤ (r.matrix:ℤ))
    {x ρ : ℝ} (hx : (Input.parameter r).Inside x) (h0 : 0≤x)
    (hρ : (lowerRadius:ℝ)≤ρ ∧ ρ≤(upperRadius:ℝ)) :
    discrepancy (2*Real.arctan x) referenceAngle ρ ≤ ((toQ r.matrix:ℚ):ℝ) := by
  have hh := difference_enclosed hw hg hx h0
    (r':=Input.refRow) CRef.checked Input.ref_valid Input.ref_inside (by norm_num [Input.refX]) hρ
  have hangle : (Input.refX:ℝ)=referenceHalfAngle := by norm_num [Input.refX,referenceHalfAngle]
  rw [hangle] at hh
  change (Fixed.S:ℝ)*discrepancy (2*Real.arctan x) referenceAngle ρ ≤ _ at hh
  have hu : (wt w CRef.tab:ℝ) ≤ (r.matrix:ℝ) := by exact_mod_cast hnum
  have hs : 0 < (Fixed.S:ℝ) := by norm_num [Fixed.S]
  have hr : ((toQ r.matrix:ℚ):ℝ)=(r.matrix:ℝ)/(Fixed.S:ℝ) := by
    norm_num [toQ,scale,Fixed.S]
  rw [hr]
  apply (le_div_iff₀ hs).mpr
  simpa only [mul_comm] using hh.trans hu

#print axioms row_D_of_checked
end Bohr135.Axis.Difference
