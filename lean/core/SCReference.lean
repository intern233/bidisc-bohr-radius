import SCChecked
import SCPhaseSound
import AnchorCoordinates
import C59PairBridge
import AxisRecurrence
noncomputable section
open scoped ComplexConjugate
open Bohr135.Axis.Input
namespace BidiscBohr.SC

def referenceHalfAngle : ℝ := 3558954454/10^10
def referenceAngle := 2*Real.arctan referenceHalfAngle

theorem reference_parameters :
    (C:ℝ)=(D:ℝ)*Real.cos referenceAngle ∧ (S:ℝ)=(D:ℝ)*Real.sin referenceAngle := by
  have h := Anchor.double_arctan_coordinates referenceHalfAngle
  rw [referenceAngle,h.1,h.2]
  norm_num [referenceHalfAngle,C,D,S]

private theorem lag_scale (j k : ℕ) (c : ℝ)
    (ih : ∀ p q, p+q<j+k → (basis p q:ℝ)=(D:ℝ)^(p+q)*reciprocalCoeff c p q) :
    (D:ℝ)*(first j k:ℝ) = (D:ℝ)^(j+k)*(firstShift c j k+firstShift c k j) ∧
    (D:ℝ)^2*(diag j k:ℝ)=(D:ℝ)^(j+k)*doubleShift c j k := by
  have hx : (D:ℝ)*(lag basis j k 1 0:ℝ)=(D:ℝ)^(j+k)*firstShift c j k := by
    cases j with
    | zero => simp [lag,firstShift]
    | succ j =>
      simp only [lag,Nat.succ_sub_one,Nat.zero_le,and_true,Nat.le_add_left,if_true,Nat.sub_zero,firstShift]
      rw [ih j k (by omega),show j+1+k=(j+k)+1 by omega,pow_succ]; ring
  have hy : (D:ℝ)*(lag basis j k 0 1:ℝ)=(D:ℝ)^(j+k)*firstShift c k j := by
    cases k with
    | zero => simp [lag,firstShift]
    | succ k =>
      simp only [lag,Nat.succ_sub_one,Nat.zero_le,true_and,Nat.le_add_left,if_true,Nat.sub_zero,firstShift]
      rw [ih j k (by omega),reciprocalCoeff_swap c j k,show j+(k+1)=(j+k)+1 by omega,pow_succ]; ring
  constructor
  · simp only [first,Int.cast_add,mul_add,hx,hy]
  · cases j with
    | zero => simp [diag,lag,doubleShift]
    | succ j =>
      cases k with
      | zero => simp [diag,lag,doubleShift]
      | succ k =>
        simp only [diag,lag,Nat.succ_sub_one,Nat.le_add_left,and_self,if_true,doubleShift]
        rw [ih j k (by omega),show j+1+(k+1)=(j+k)+2 by omega,pow_add]; ring

private theorem original_reciprocal_step (c : ℝ) (j k : ℕ) (hn : j+k≠0) :
    reciprocalCoeff c j k = c*(firstShift c j k+firstShift c k j)-doubleShift c j k := by
  have h := reciprocal_step_all c j k hn
  have h₁ : rleft (reciprocalCoeff c) j k=firstShift c j k := by cases j <;> rfl
  have h₂ : rdown (reciprocalCoeff c) j k=firstShift c k j := by
    cases k with
    | zero => rfl
    | succ k => exact reciprocalCoeff_swap c j k
  have h₃ : rcross (reciprocalCoeff c) j k=doubleShift c j k := by cases j <;> cases k <;> rfl
  rwa [h₁,h₂,h₃] at h

/-- All integer entries in the reference denominator table are the true
reciprocal Taylor coefficients, with exactly the stated homogeneous scale. -/
theorem basis_reference (j k : ℕ) (hn : j+k≤12) :
    (basis j k:ℝ)=(D:ℝ)^(j+k)*reciprocalCoeff (Real.cos referenceAngle) j k := by
  induction d : j+k using Nat.strong_induction_on generalizing j k with
  | h d ih =>
    have htest := (checkedBasis j k hn).1
    by_cases hz : j+k=0
    · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp hz
      rw [← d,htest]; simp [calcBasis,reciprocalCoeff]
    · have hless (p q : ℕ) (h : p+q<j+k) :
          (basis p q:ℝ)=(D:ℝ)^(p+q)*reciprocalCoeff (Real.cos referenceAngle) p q :=
        ih (p+q) (by omega) p q (by omega) rfl
      obtain ⟨ha,hb⟩ := lag_scale j k _ hless
      rw [← d,htest,calcBasis,if_neg hz]
      push_cast
      rw [original_reciprocal_step _ _ _ hz,reference_parameters.1]
      linear_combination Real.cos referenceAngle*ha-hb

private def all_lags (j k : ℕ) (hn : j+k≤12) :
    (D:ℝ)*(first j k:ℝ)=(D:ℝ)^(j+k)*(firstShift (Real.cos referenceAngle) j k+firstShift (Real.cos referenceAngle) k j) ∧
    (D:ℝ)^2*(diag j k:ℝ)=(D:ℝ)^(j+k)*doubleShift (Real.cos referenceAngle) j k :=
  lag_scale j k (Real.cos referenceAngle) (fun p q hp => basis_reference p q (by omega))

/-- Exact complex numerator for the normalized support phase. The sign in
the imaginary integer component encodes the complex conjugation. -/
theorem hnum_reference (j k : ℕ) (hn : j+k≤12) :
    (hnum j k).val = (2*(D:ℝ)^(j+k):ℝ) * conj (Original.coeff referenceAngle j k) := by
  obtain ⟨ha,hb⟩ := all_lags j k hn
  rw [← polarModelCoeff_eq_original referenceAngle j k,polarModelCoeff_explicit]
  apply Complex.ext
  · simp only [Gauss.val,hnum,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.conj_re,
      add_zero,sub_zero]
    rw [reference_parameters.1]
    linear_combination Real.cos referenceAngle*ha-2*hb
  · simp only [Gauss.val,hnum,Int.cast_neg,Int.cast_mul,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero,Complex.conj_im,zero_pow (by decide : (2:ℕ)≠0),sub_zero,
      Real.sqrt_one,one_mul]
    rw [reference_parameters.2]
    linear_combination -Real.sin referenceAngle*ha

theorem scaledPhase_reference (r : ℝ) (j k : ℕ) (hn : j+k≤12) :
    scaledPhase r j k = ((W*r^(j+k):ℝ):ℂ)*conj (Original.coeff referenceAngle j k) /
      (‖Original.coeff referenceAngle j k‖:ℂ) := by
  let h := hnum j k
  let z := Original.coeff referenceAngle j k
  let t : ℝ := 2*(D:ℝ)^(j+k)
  have ht : 0<t := by
    have hd : (0:ℝ)<D := by norm_num [D]
    exact mul_pos (by norm_num) (pow_pos hd _)
  have eh : h.val=(t:ℂ)*conj z := hnum_reference j k hn
  have es : Real.sqrt (((h.re^2+h.im^2:ℤ):ℝ))=‖h.val‖ := by
    simp only [Complex.norm_def,Complex.normSq_apply,Gauss.val,Int.cast_add,Int.cast_pow,pow_two,Int.cast_mul]
  have en : ‖h.val‖=t*‖z‖ := by rw [eh,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,Complex.norm_conj]
  change (((W:ℝ)*r^(j+k)/Real.sqrt (((h.re^2+h.im^2:ℤ):ℝ)):ℝ):ℂ)*h.val=_
  rw [es,en,eh]
  change (((W:ℝ)*r^(j+k)/(t*‖z‖):ℝ):ℂ)*((t:ℂ)*conj z)=((W*r^(j+k):ℝ):ℂ)*conj z/(‖z‖:ℂ)
  push_cast
  by_cases hz : z=0
  · simp [hz]
  · have ht' : (t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hz' : (‖z‖:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    field_simp
    <;> ring

#print axioms basis_reference
#print axioms hnum_reference
#print axioms scaledPhase_reference
end BidiscBohr.SC
