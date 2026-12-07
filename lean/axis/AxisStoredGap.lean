import AxisRawRadius
import AxisMaximum
import AxisReference
import AxisRawRefStats
namespace Bohr135.Axis.Input
open Finset BidiscBohr.Original
noncomputable section

theorem chart_angles {x : ℝ} (hx : x∈Set.Icc (0:ℝ) 1) : 2*Real.arctan x∈angles := by
  have ht := Real.arctan_le_arctan_iff.mpr hx.2
  rw [Real.arctan_one] at ht
  exact ⟨by have := Real.arctan_nonneg.mpr hx.1; linarith,by linarith only [ht]⟩

theorem stored_gap (r : Row) (G : Grid) (ss : Raw.LayerStats) (hG : Valid r G)
    (hs : Raw.checkStats (rowOf r) G ss) (x ρ : ℝ) (hx : (parameter r).Inside x)
    (hbox : x∈Set.Icc (0:ℝ) 1) (hρ₀ : (lowerRadius:ℝ)≤ρ) (hρ : ρ≤(upperRadius:ℝ))
    (hcheck : (r.gap:ℤ)≤Raw.gap Raw.refStats ss) :
    (toQ r.gap:ℝ) ≤ (familyMaximum ρ - phi ρ (2*Real.arctan x))/2 := by
  have h₀ : 0≤ρ := ((by norm_num [lowerRadius] : (0:ℝ)≤(lowerRadius:ℝ)).trans hρ₀)
  let M := familyMaximum ρ/2
  have ha : (refX:ℝ)∈Set.Icc (0:ℝ) 1 := by norm_num [refX,Set.mem_Icc]
  have hxmax := energy_le_max _ ρ (chart_angles hbox) h₀ hρ
  have hrmax := energy_le_max _ ρ (chart_angles ha) h₀ hρ
  have hg := true_reference_gap (2*Real.arctan x) (2*Real.arctan (refX:ℝ)) ρ M h₀ hρ hxmax hrmax
  let f := fun n => (Raw.radiusPow n).times ((Raw.layerInterval Raw.refStats n).minus (Raw.layerInterval ss n))
  have ht := sum_contains (F:=fun n => ofI (f n)) 16 (f:=fun n=>energyTerm ρ (2*Real.arctan (refX:ℝ)) n-energyTerm ρ (2*Real.arctan x) n) (by
    intro n hn
    have hb := Fixed.times_mem (pow_sound (radius_sound hρ₀ hρ) n)
      (Fixed.minus_mem (stats_cover refRow Raw.refGrid Raw.refStats ref_valid Raw.refStatsValid _ ref_inside ha.1 (by omega : n≤15)).1
        (stats_cover r G ss hG hs x hx hbox.1 (by omega : n≤15)).1)
    simpa only [f,ofTimes,ofPow,ofMinus,energyTerm,←mul_sub] using hb)
  rw [← ofSum] at ht
  have hb := (Fixed.minus_mem ht (tail_sound (radius_sound hρ₀ hρ))).1
  let rawB := (Raw.sumBlocks f 16).minus Raw.tailBox
  have hrb : ((rawB.lo:ℤ):ℝ) ≤ (Fixed.S:ℝ)*_ := hb
  have hh : (r.gap:ℝ)≤max 0 (rawB.lo:ℝ) := by exact_mod_cast hcheck
  have hS : (0:ℝ)<Fixed.S := by norm_num [Fixed.S]
  have low : (toQ r.gap:ℝ) ≤ max 0 ((∑ n∈range 16,(energyTerm ρ (2*Real.arctan (refX:ℝ)) n-
      energyTerm ρ (2*Real.arctan x) n))-2*ρ^16*Real.sqrt 17) := by
    unfold toQ
    push_cast
    change (r.gap:ℝ)/(Fixed.S:ℝ)≤_
    apply (div_le_iff₀ hS).mpr
    rw [mul_comm _ (Fixed.S:ℝ),mul_max_of_nonneg _ _ hS.le,mul_zero]
    exact hh.trans (max_le_max_left _ hrb)
  rw [phi_as_energy _ ρ h₀ hρ]
  dsimp [M] at hg
  linarith only [low,hg]

#print axioms stored_gap
end
end Bohr135.Axis.Input
