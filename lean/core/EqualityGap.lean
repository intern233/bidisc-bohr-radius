import PolarModelGap
import Mathlib.Topology.Algebra.InfiniteSum.Order
noncomputable section
namespace Bohr135.Polar
open BidiscBohr Finset

theorem polar_11_rigidity (c s u q : ℝ) (hcs : c^2+s^2=1) (hs : 0<s) (hc : c≠0)
    (hd : u^2+q^2≤1) (he : ‖polarModelCoeff c s u q 1 1‖=‖polarModelCoeff c s 0 0 1 1‖) : u=0 ∧ q=0 := by
  have gap := BidiscBohr.SupportLayers.mixed_modulus_loss c s u q hcs hs.le hd
  rw [he] at gap
  have h : s*c^2*(u^2+q^2) ≤ 0 := by linarith only [gap]
  have z : u^2+q^2≤0 := nonpos_of_mul_nonpos_right h (mul_pos hs (sq_pos_of_ne_zero hc))
  exact ⟨by nlinarith [sq_nonneg u,sq_nonneg q],by nlinarith [sq_nonneg u,sq_nonneg q]⟩

/-- Recover the constants stated on page twelve with the manuscript's
normalization M(H)=2 M(h). The final two bounds are on Euclidean distances. -/
theorem stability_constants (ε t K lost d u q : ℝ) (hε : 0<ε) (ht : 0≤t)
    (strictGap : t/20000≤ε/2) (hK : K≤2149/1000)
    (hLost : lost≤ε+2*K*t) (curvature : (19/100)*d^2≤lost)
    (pairLoss : (1/50)*(u^2+q^2)≤lost) :
    t≤10000*ε ∧ lost≤43001*ε ∧ |d|<480*Real.sqrt ε ∧ Real.sqrt (u^2+q^2)<1500*Real.sqrt ε := by
  have tB : t≤10000*ε := by linarith only [strictGap]
  have ltB : lost≤43001*ε := by nlinarith only [hLost,mul_nonneg (sub_nonneg.mpr hK) ht,tB,hε]
  have re := Real.sq_sqrt hε.le
  have re' := Real.sqrt_pos.mpr hε
  refine ⟨tB,ltB,?_,?_⟩
  · apply (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow,re];nlinarith only [curvature,ltB,hε]
  · apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),mul_pow,re];nlinarith only [pairLoss,ltB,hε]

end Bohr135.Polar
#print axioms Bohr135.Polar.polar_11_rigidity
#print axioms Bohr135.Polar.stability_constants
