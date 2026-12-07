import SwapFrozenShift
import FrozenRadius
open scoped BigOperators MatrixOrder ComplexOrder
namespace BidiscBohr.Certificate.Frozen
open Bohr135.Sector Bidisc.CoeffGram Optim.BohrRadius PositiveReal Bohr135.Bootstrap

theorem first_shift (u : Fin 66 → ℂ) (hu : ∀ i, ‖u i‖=1)
    (hr : (originalResidual true).PosSemidef) (hc : ∀ k,(originalCube true k).PosSemidef) :
    (frozenShift u true).PosSemidef :=
  phased_shift_positive (J true) matrixBase matrixMode (matrixP true) (matrixQ true) u hu hr hc

theorem degree_ten_of_64 (hz : ZInvariant) (hr : (originalResidual true).PosSemidef)
    (hc : ∀ k,(originalCube true k).PosSemidef) {H : ℂ × ℂ → ℂ} {a : ℕ → ℕ → ℂ}
    (hH : Normalized H) (ha : HasBidiscCoefficients H a) :
    (∑ i : Fin 66, if i=0 then 0 else packetRad i*‖a (monomial i).1 (monomial i).2‖) ≤ packetB := by
  apply bound_of_dual hH ha
  intro u hu h1 h2
  have ho := first_shift (fun i => u (swap66 i)) (fun i => hu _) hr hc
  have hfalse : (frozenShift u false).PosSemidef := by
    rw [swappedShift hz]
    exact ho.submatrix swap66
  exact ⟨frozenDual u,first_shift u hu hr hc,hfalse,phaseDual_row _ _ _ _ _,
    phaseDual_col _ _ _ _ _ h1 h2⟩

theorem total_of_64 (hz : ZInvariant) (hr : (originalResidual true).PosSemidef)
    (hc : ∀ k,(originalCube true k).PosSemidef) (H : ℂ × ℂ → ℂ) (a : Coeff)
    (hH : Normalized H) (ha : HasBidiscCoefficients H a) :
    Summable (fun n => (baseRadiusQ:ℝ)^n*actualMass a n) ∧
    ∑' n, (baseRadiusQ:ℝ)^n*actualMass a n<1 := by
  have h := degree_ten_of_64 hz hr hc hH ha
  rw [raw_sum_eq] at h
  apply base_radius_from_low_layers _ (actualMass_nonneg a) (actualMass_le hH ha)
  simpa [packetB,certificateQ] using h
theorem radius_of_one_direction (hz : ZInvariant) (hr : (originalResidual true).PosSemidef)
    (hc : ∀ k,(originalCube true k).PosSemidef) : 4192/13843≤bohrRadius := by
  apply le_bohrRadius_of_positiveReal (by norm_num)
  intro H a hH ha N
  have h := total_of_64 hz hr hc H a hH ha
  have rb : (0:ℝ)≤(baseRadiusQ:ℝ) := by norm_num [baseRadiusQ]
  simpa [baseRadiusQ] using (finite_rectangle_le a rb h.1 N).trans h.2.le
#print axioms radius_of_one_direction
end BidiscBohr.Certificate.Frozen
