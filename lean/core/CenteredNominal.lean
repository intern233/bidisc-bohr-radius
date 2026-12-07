import SectorAngles
import SectorFamily
import SectorRecurrence
import C59PairBridge

namespace Bohr135.Sector
open Bohr135.Bootstrap BidiscBohr BidiscBohr.Original Finset

/-- A Bernstein sector containing the half-angle parameter gives the required
bound for the full Taylor series of the actual rational function hTheta. -/
theorem centered_nominal_of_cover (θ : ℝ) (hθ : θ ∈ angles)
    (hcover : Covered (halfAngle θ)) :
    (certificateQ:ℝ)-1+(∑' n, familyLayer θ n) ≤ 1468731/10000000000000 := by
  obtain ⟨a,b,P,u,v,hp,hc⟩ := hcover
  apply original_total_of_cell θ hp hc
  intro i hn
  obtain ⟨hcos,hsin⟩ := chart_parameters hθ hc
  change evalInt 2 (C a b) u v / evalInt 2 (D a b) u v = Real.cos θ at hcos
  change evalInt 2 (S a b) u v / evalInt 2 (D a b) u v = Real.sin θ at hsin
  have hm := eval_model hp hc.2.2.1 i hn
  dsimp only at hm
  rw [hcos,hsin,polarModelCoeff_eq_original] at hm
  exact hm

/-- The remaining operator-theoretic inputs are the compression coercivity and
an approximation of each homogeneous layer by one centered model. -/
theorem leakage_of_cover (θ : ℝ) (hθ : θ ∈ angles) (hcover : Covered (halfAngle θ))
    {g : ℕ → ℝ} {t : ℝ} (ht : 0≤t) (hg : ∀ n, 0≤g n) (hnew : ∀ n, g n ≤ 2*Real.sqrt n)
    (hwin : 1 ≤ ∑' n, (radiusQ:ℝ)^n*g n)
    (hcomp : t ≤ ((certificateQ:ℝ) - ∑ n ∈ range 11, (baseRadiusQ:ℝ)^n*g n) /
      (2*(414/1000)*(7/2000)*(1+998/1000)))
    (hclose : ∀ n, (weightQ n:ℝ)*g n ≤ familyLayer θ n + t*momentTerm 2 n) :
    t < 45181/1000000000 := by
  have hs : Summable (fun n => (weightQ n:ℝ)*g n) := by
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (Rat.cast_nonneg.mpr (weightQ_nonneg n)) (hg n)) ?_
      (moment_summable 0 (by decide))
    intro n
    simp only [momentTerm,pow_zero,mul_one]
    rw [mul_comm (2*_)]
    exact mul_le_mul_of_nonneg_left (hnew n) (Rat.cast_nonneg.mpr (weightQ_nonneg n))
  have hsum := hs.hasSum.add (cutoff_sum g)
  have hsplit : (fun n => (weightQ n:ℝ)*g n + (cutoff n:ℝ)*g n) =
       (fun n => (radiusQ:ℝ)^n*g n) := by
    funext n
    rw [split_weight,add_mul]
  rw [hsplit] at hsum
  rw [hsum.tsum_eq] at hwin
  exact bootstrap_from_layers ht hcomp (family_total_tail θ).1
    (centered_nominal_of_cover θ hθ hcover) hs (by linarith only [hwin]) hclose

#print axioms centered_nominal_of_cover
#print axioms leakage_of_cover
end Bohr135.Sector
