import AxisIndexed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import AxisAngle
namespace Bohr135.Axis.Input
set_option maxRecDepth 100000

theorem rowAt_mem (i : ℕ) (hi : i<679) : rowAt i∈rows := by
  have h : i<rows.length := count ▸ hi
  simpa [rowAt,List.getElem?_eq_getElem h] using (List.getElem_mem (l:=rows) h)

private theorem bounded_rows : rows.all (fun r=>decide (r.hi≤scale)) := by decide +kernel

theorem registered_angle (i : ℕ) (hi : i<679) (x ρ : ℝ) (hx : (parameter (rowAt i)).Inside x)
    (hlo : (lowerRadius:ℝ)≤ρ) :
    (toQ (rowAt i).angle : ℝ)≤ρ^2*Real.sin (2*Real.arctan x)*Real.cos (2*Real.arctan x)^2/2 := by
  let r := rowAt i
  have hs : (0:ℝ)<(scale:ℝ) := by norm_num [scale]
  have hrhi := of_decide_eq_true ((List.all_eq_true.mp bounded_rows) r (rowAt_mem i hi))
  have hc : Real.cos (2*Real.arctan x)=(1-x^2)/(1+x^2) := by
    rw [Real.cos_two_mul,Real.cos_sq_arctan]
    field_simp; ring
  have hsin : Real.sin (2*Real.arctan x)=2*x/(1+x^2) := by
    rw [Real.sin_two_mul,Real.sin_arctan,Real.cos_arctan]
    have h : 0<1+x^2 := by positivity
    field_simp [Real.sqrt_ne_zero'.mpr h]
    simp [Real.sq_sqrt h.le]
  have hl : (toQ r.lo:ℝ)≤x := by
    unfold toQ; push_cast
    apply (div_le_iff₀ hs).mpr
    simpa [r,parameter,scale,Fixed.S,mul_comm] using hx.1
  have hh : x≤(toQ r.hi:ℝ) := by
    unfold toQ; push_cast
    apply (le_div_iff₀ hs).mpr
    simpa [r,parameter,scale,Fixed.S,mul_comm] using hx.2
  have hhi : (toQ r.hi:ℝ)≤1 := by
    unfold toQ; push_cast
    rw [div_le_iff₀ hs,one_mul]
    exact_mod_cast hrhi
  rw [hc,hsin]
  exact actual_angle (rowAt_mem i hi) hl hh hhi hlo

#print axioms registered_angle
end Bohr135.Axis.Input
