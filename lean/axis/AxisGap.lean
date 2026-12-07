import AxisEnergy
import AxisAngle

namespace Bohr135.Axis.Input
open Finset BidiscBohr.Original
noncomputable section
def sumBlocks (f : ℕ → Fixed) : ℕ → Fixed
  | 0 => constZero
  | n+1 => (sumBlocks f n).plus (f n)
def totals (r : Row) (G : Grid) (n : ℕ) := sumBlocks (fun j => familyAbs r G j (n-j)) (n+1)
def radiusBox : Fixed := ⟨374878573426575639056189843,374879563778607067360409763⟩
def radiusPow : ℕ → Fixed | 0=>constOne | n+1=>(radiusPow n).times radiusBox
def tailBox : Fixed := (((radiusPow 16).times (Fixed.point 17).root).times (Fixed.point 2))
def lowerGap (r₀ r : Row) (G₀ G : Grid) : ℤ :=
  max 0 (((sumBlocks (fun n =>
    (radiusPow n).times ((totals r₀ G₀ n).minus (totals r G n))) 16).minus tailBox).lo)

theorem sum_contains {F : ℕ → Fixed} {f : ℕ → ℝ} (n : ℕ) (h : ∀ j<n,(F j).Inside (f j)) :
    (sumBlocks F n).Inside (∑ j ∈ range n,f j) := by
  induction n with
  | zero => simpa [sumBlocks,constZero] using Fixed.point_mem 0
  | succ n ih =>
    rw [sum_range_succ]
    exact Fixed.plus_mem (ih (fun j hj => h j (by omega))) (h n (by omega))

theorem totals_sound (r : Row) (G : Grid) (hG : Valid r G) (x : ℝ)
    (hx : (parameter r).Inside x) (h0 : 0≤x) {n : ℕ} (hn : n≤15) :
    (totals r G n).Inside (coeffLayer (2*Real.arctan x) n) :=
  sum_contains (n+1) (fun j hj => centered_abs r G hG x hx h0 j (n-j) (by omega))

theorem radius_sound {ρ : ℝ} (ha : (lowerRadius:ℝ)≤ρ) (hb : ρ≤(upperRadius:ℝ)) :
    radiusBox.Inside ρ := by
  unfold Fixed.Inside radiusBox
  have hs : 0≤(Fixed.S:ℝ) := by norm_num [Fixed.S]
  have h₁ := mul_le_mul_of_nonneg_left ha hs
  have h₂ := mul_le_mul_of_nonneg_left hb hs
  norm_num [Fixed.S,lowerRadius,upperRadius] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

theorem pow_sound {ρ : ℝ} (h : radiusBox.Inside ρ) (n : ℕ) : (radiusPow n).Inside (ρ^n) := by
  induction n with
  | zero => simpa [radiusPow,constOne] using Fixed.point_mem 1
  | succ n ih => simpa only [radiusPow,pow_succ] using Fixed.times_mem ih h

theorem tail_sound {ρ : ℝ} (h : radiusBox.Inside ρ) : tailBox.Inside (2*ρ^16*Real.sqrt 17) := by
  have a : (Fixed.point 17).Inside 17 := by simpa using Fixed.point_mem 17
  have h₁ := Fixed.sqrt_sound (by norm_num : (0:ℝ)≤17) (Fixed.root_ok _ (by decide) (by decide)) a
  have b : (Fixed.point 2).Inside 2 := by simpa using Fixed.point_mem 2
  have q := Fixed.times_mem (Fixed.times_mem (pow_sound h 16) h₁) b
  convert q using 1 <;> first | rfl | ring

/-- The exported dyadic lower number bounds the genuine centered energy gap
at all radii and throughout the entire leaf, as soon as its two reciprocal
tables pass and the proposed integer bound is verified. -/
theorem gap_sound (r₀ r : Row) (G₀ G : Grid) (hG₀ : Valid r₀ G₀) (hG : Valid r G)
    (x₀ x ρ M : ℝ) (hx₀ : (parameter r₀).Inside x₀) (hx : (parameter r).Inside x)
    (h₀ : 0≤x₀) (hz : 0≤x) (hρ₀ : (lowerRadius:ℝ)≤ρ) (hρ : ρ≤(upperRadius:ℝ))
    (hm₀ : (∑' n,energyTerm ρ (2*Real.arctan x₀) n)≤M)
    (hm : (∑' n,energyTerm ρ (2*Real.arctan x) n)≤M)
    (hcheck : (r.gap:ℤ)≤lowerGap r₀ r G₀ G) :
    (toQ r.gap:ℝ)≤ M-(∑' n,energyTerm ρ (2*Real.arctan x) n) := by
  have hR := radius_sound hρ₀ hρ
  have htot := sum_contains 16 (f:=fun n => energyTerm ρ (2*Real.arctan x₀) n-energyTerm ρ (2*Real.arctan x) n) (by
    intro j hj
    have h := Fixed.times_mem (pow_sound hR j)
      (Fixed.minus_mem (totals_sound r₀ G₀ hG₀ x₀ hx₀ h₀ (by omega : j≤15))
        (totals_sound r G hG x hx hz (by omega : j≤15)))
    simpa only [energyTerm,←mul_sub] using h)
  have hl := (Fixed.minus_mem htot (tail_sound hR)).1
  have hs : (0:ℝ)<Fixed.S := by norm_num [Fixed.S]
  have htrue := true_reference_gap (2*Real.arctan x) (2*Real.arctan x₀) ρ M
    ((by norm_num [lowerRadius] : (0:ℝ)≤(lowerRadius:ℝ)).trans hρ₀) hρ hm hm₀
  apply le_trans _ htrue
  unfold toQ
  push_cast
  change (r.gap:ℝ)/(Fixed.S:ℝ)≤_
  apply (div_le_iff₀ hs).mpr
  unfold lowerGap at hcheck
  have hi : (r.gap:ℝ) ≤ max 0
    (((sumBlocks (fun n => (radiusPow n).times ((totals r₀ G₀ n).minus (totals r G n))) 16).minus tailBox).lo:ℝ) := by exact_mod_cast hcheck
  apply hi.trans
  rw [mul_comm _ (Fixed.S:ℝ),mul_max_of_nonneg _ _ hs.le,mul_zero]
  exact max_le_max_left _ hl

#print axioms gap_sound
end
end Bohr135.Axis.Input
