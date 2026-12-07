import AxisRecurrence
import ReciprocalAngular

noncomputable section
namespace Bohr135.Axis.Input
open Bohr135.Axis BidiscBohr

private theorem chart (t : ℝ) :
    Real.cos (2*Real.arctan t) = (1-t^2)/(1+t^2) ∧
    Real.sin (2*Real.arctan t) = 2*t/(1+t^2) := by
  constructor
  · rw [Real.cos_two_mul,Real.cos_sq_arctan]
    field_simp
    ring
  · rw [Real.sin_two_mul,Real.sin_arctan,Real.cos_arctan]
    have h : 0<1+t^2 := by positivity
    field_simp [Real.sqrt_ne_zero'.mpr h]
    simp [Real.sq_sqrt h.le]

theorem rawChart_mem (A : Fixed) {x : ℝ} (hx : A.Inside x) :
    (rawCos A).Inside (Real.cos (2*Real.arctan x)) ∧
    (rawSin A).Inside (Real.sin (2*Real.arctan x)) := by
  have h := Fixed.square_mem hx
  have one : constOne.Inside 1 := by simpa [constOne] using Fixed.point_mem 1
  have den := Fixed.plus_mem one h
  have hp : 0<(constOne.plus A.sqr).lo := by
    change 0<1*Fixed.S + (Fixed.abs A).lo^2 / Fixed.S
    have hS : 0<Fixed.S := by decide
    have hnn := Int.ediv_nonneg (sq_nonneg (Fixed.abs A).lo) hS.le
    omega
  have hl : (constOne.plus A.sqr).lo≤(constOne.plus A.sqr).hi := by
    exact_mod_cast den.1.trans den.2
  have hi := Fixed.recip_sound (Fixed.inv_ok _ hp hl) den
  rw [(chart x).1,(chart x).2]
  constructor
  · simpa [rawCos,div_eq_mul_inv] using Fixed.times_mem (Fixed.minus_mem one h) hi
  · simpa [rawSin,div_eq_mul_inv,two_mul] using Fixed.times_mem (Fixed.plus_mem hx hx) hi

private theorem whole_mem {x : ℝ} (hx : |x|≤1) : whole.Inside x := by
  have hs : (0:ℝ)≤Fixed.S := by norm_num [Fixed.S]
  obtain ⟨ha,hb⟩ := abs_le.mp hx
  unfold whole Fixed.Inside
  push_cast
  constructor
  · simpa using mul_le_mul_of_nonneg_left ha hs
  · simpa using mul_le_mul_of_nonneg_left hb hs

theorem actual_inverse (r : Row) (G : Grid) (hdata : Valid r G) (x : ℝ)
    (hx : (parameter r).Inside x) (j k : ℕ) (hn : j+k≤15) :
    (lookup G false j k).Inside (reciprocalCoeff (Real.cos (2*Real.arctan x)) j k) := by
  let a := (midNum r : ℝ)/(Fixed.S:ℝ)
  have hs : 0<(Fixed.S:ℝ) := by norm_num [Fixed.S]
  have has : (Fixed.S:ℝ)*a=(midNum r:ℝ) := by dsimp [a]; field_simp
  have ha : (midParameter r).Inside a := by
    unfold midParameter Fixed.Inside
    rw [has]
    exact ⟨le_refl _,le_refl _⟩
  have him := (rawChart_mem _ ha).1
  have hip := Fixed.intersection_mem (rawChart_mem _ hx).1 (whole_mem (Real.abs_cos_le_one _))
  apply (enclosed_inverse r G hdata (Real.cos (2*Real.arctan x)) (Real.cos (2*Real.arctan a))
      hip him (fun j k => whole_mem (reciprocal_norm j k _))
      (fun j k => whole_mem (reciprocal_norm j k _)) _ j k hn).2
  intro p q
  have d : |(Fixed.S:ℝ)*(x-a)|≤(width r:ℝ) := by
    rw [mul_sub,has]
    apply abs_le.mpr
    change (r.lo:ℝ)≤(Fixed.S:ℝ)*x ∧ (Fixed.S:ℝ)*x≤(r.hi:ℝ) at hx
    have hlohi : r.lo≤r.hi := by exact_mod_cast hx.1.trans hx.2
    have lh : r.lo≤midNum r := by unfold midNum; omega
    have rh : midNum r≤r.hi := by unfold midNum; omega
    have hl : (midNum r:ℝ)-r.lo≤(width r:ℝ) := by
      rw [← Nat.cast_sub lh]
      exact_mod_cast le_max_left (midNum r-r.lo) (r.hi-midNum r)
    have hh : (r.hi:ℝ)-midNum r≤(width r:ℝ) := by
      rw [← Nat.cast_sub rh]
      exact_mod_cast le_max_right (midNum r-r.lo) (r.hi-midNum r)
    constructor <;> linarith only [hh,hl,hx.1,hx.2]
  have hc := mul_le_mul_of_nonneg_left (reciprocal_halfAngle p q x a) hs.le
  rw [abs_mul,abs_of_nonneg hs.le] at d ⊢
  have h := mul_le_mul_of_nonneg_left d (show 0≤2*((p:ℝ)+q) by positivity)
  unfold wt
  push_cast
  linarith only [hc,h]

#print axioms actual_inverse
end Bohr135.Axis.Input
