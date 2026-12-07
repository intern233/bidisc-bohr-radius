import AxisInputSemantics
import C59PairBridge

noncomputable section
namespace Bohr135.Axis.Input
open BidiscBohr

private theorem sine_enclosure (r : Row) (x : ℝ) (hx : (parameter r).Inside x)
    (h0 : 0≤x) : (sin r).Inside (Real.sin (2*Real.arctan x)) := by
  have ss : 0≤Real.sin (2*Real.arctan x) := Real.sin_nonneg_of_mem_Icc
    ⟨by have := Real.arctan_nonneg.mpr h0; linarith,by linarith only [Real.arctan_lt_pi_div_two x]⟩
  have hs : 0≤(Fixed.S:ℝ) := by norm_num [Fixed.S]
  apply Fixed.intersection_mem (rawChart_mem _ hx).2
  unfold nonnegUnit Fixed.Inside
  push_cast
  exact ⟨mul_nonneg hs ss,(mul_le_of_le_one_right hs (Real.sin_le_one _))⟩

private theorem cosine_enclosure (r : Row) (x : ℝ) (hx : (parameter r).Inside x) :
    (cos r).Inside (Real.cos (2*Real.arctan x)) := by
  apply Fixed.intersection_mem (rawChart_mem _ hx).1
  have hs : 0≤(Fixed.S:ℝ) := by norm_num [Fixed.S]
  have hh := abs_le.mp (Real.abs_cos_le_one (2*Real.arctan x))
  change ((-Fixed.S:ℤ):ℝ)≤(Fixed.S:ℝ)*_ ∧ (Fixed.S:ℝ)*_≤(Fixed.S:ℝ)
  push_cast
  exact ⟨by simpa using mul_le_mul_of_nonneg_left hh.1 hs,mul_le_of_le_one_right hs hh.2⟩

theorem centered_components (r : Row) (G : Grid) (hG : Valid r G) (x : ℝ)
    (hx : (parameter r).Inside x) (h0 : 0≤x) (j k : ℕ) (hn : j+k≤15) :
    let θ := 2*Real.arctan x
    (familyReal r G j k).Inside (Original.coeff θ j k).re ∧
    (familyImag r G j k).Inside (Original.coeff θ j k).im := by
  let θ := 2*Real.arctan x
  let c := Real.cos θ
  let s := Real.sin θ
  let p := lookup G false
  have lp (i m : ℕ) (h : i+m≤15) : (left p i m).Inside (firstShift c i m) := by
    cases i with
    | zero => simpa [left,firstShift,constZero] using Fixed.point_mem 0
    | succ i => simpa [left,firstShift] using actual_inverse r G hG x hx i m (by omega)
  have dp (i m : ℕ) (h : i+m≤15) : (down p i m).Inside (firstShift c m i) := by
    cases m with
    | zero => simpa [down,firstShift,constZero] using Fixed.point_mem 0
    | succ m =>
      rw [firstShift,reciprocalCoeff_swap c m i]
      simpa [down] using actual_inverse r G hG x hx i m (by omega)
  have cp : (cross p j k).Inside (doubleShift c j k) := by
    cases j with
    | zero => simpa [cross,doubleShift,constZero] using Fixed.point_mem 0
    | succ j =>
      cases k with
      | zero => simpa [cross,doubleShift,constZero] using Fixed.point_mem 0
      | succ k => simpa [cross,doubleShift] using actual_inverse r G hG x hx j k (by omega)
  have half := Fixed.half_mem (Fixed.plus_mem (lp j k hn) (dp j k hn))
  have re := Fixed.minus_mem (Fixed.times_mem (cosine_enclosure r x hx) half) cp
  have im := Fixed.times_mem (sine_enclosure r x hx h0) half
  have hmodel := polarModelCoeff_eq_original θ j k
  rw [polarModelCoeff_explicit] at hmodel
  change (familyReal r G j k).Inside (Original.coeff θ j k).re ∧
    (familyImag r G j k).Inside (Original.coeff θ j k).im
  rw [←hmodel]
  dsimp only
  simp only [zero_pow (by decide : 2≠0),sub_zero,add_zero,Real.sqrt_one,one_mul]
  constructor
  · convert re using 1 <;> first | rfl | (dsimp only [c,θ]; ring)
  · convert im using 1 <;> first | rfl | (dsimp only [s,c,θ]; ring)

private theorem lower_sq (A : Fixed) : 0≤(Fixed.sqr A).lo := by
  change 0≤(Fixed.abs A).lo^2/Fixed.S
  exact Int.ediv_nonneg (sq_nonneg _) (by decide)

theorem centered_abs (r : Row) (G : Grid) (hG : Valid r G) (x : ℝ)
    (hx : (parameter r).Inside x) (h0 : 0≤x) (j k : ℕ) (hn : j+k≤15) :
    (familyAbs r G j k).Inside ‖Original.coeff (2*Real.arctan x) j k‖ := by
  obtain ⟨hr,hi⟩ := centered_components r G hG x hx h0 j k hn
  let A := ((familyReal r G j k).sqr).plus (familyImag r G j k).sqr
  let v := Original.coeff (2*Real.arctan x) j k
  have hval : A.Inside (v.re^2+v.im^2) := Fixed.plus_mem (Fixed.square_mem hr) (Fixed.square_mem hi)
  have hlo : 0≤A.lo := add_nonneg (lower_sq _) (lower_sq _)
  have hhi : 0≤A.hi := by
    have hs : 0≤(Fixed.S:ℝ) := by norm_num [Fixed.S]
    have h' := (mul_nonneg hs (add_nonneg (sq_nonneg v.re) (sq_nonneg v.im))).trans hval.2
    exact_mod_cast h'
  have h := Fixed.sqrt_sound (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Fixed.root_ok A hlo hhi) hval
  change A.root.Inside ‖v‖
  rwa [Complex.norm_def,Complex.normSq_apply,← sq,← sq]

#print axioms centered_abs
end Bohr135.Axis.Input
