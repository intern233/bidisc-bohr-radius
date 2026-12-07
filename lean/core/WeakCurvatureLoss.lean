import FamilyConclusion
import Mathlib.Analysis.Calculus.LocalExtr.Basic
namespace BidiscBohr.Original
private theorem local_tangent {g : ℝ → ℝ} {D : Set ℝ} (hg : ConcaveOn ℝ D g)
    {x y d : ℝ} (hx : x ∈ D) (hy : y ∈ D) (hd : HasDerivAt g d x) :
    g y ≤ g x + d*(y-x) := by
  rcases lt_trichotomy x y with h | rfl | h
  · have hs := hg.slope_le_of_hasDerivAt hx hy h hd
    have hp := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h.le)
    have he : (y-x)*slope g x y = g y-g x := sub_smul_slope g x y
    nlinarith only [hp,he]
  · simp
  · have hs := hg.le_slope_of_hasDerivAt hy hx h hd
    have hp := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h.le)
    have he : (x-y)*slope g y x = g x-g y := sub_smul_slope g y x
    nlinarith only [hp,he]

theorem weak_curvature_angular_loss {r x y : ℝ} (hc : WeakCurvature r)
    (hx : x ∈ coreAngles) (hy : y ∈ coreAngles)
    (hm : IsMaxOn (phi r) angles x) :
    (1/20:ℝ)*(y-x)^2 ≤ phi r x - phi r y := by
  let f := phi r
  let g (t : ℝ) := f t + (1/20:ℝ)*t^2
  let d (t : ℝ) := deriv f t + (1/10:ℝ)*t
  have hg (z : ℝ) (hz : z ∈ coreAngles) : HasDerivAt g (d z) z := by
    have h := ((hc.1 z hz).hasDerivAt).add ((hasDerivAt_pow 2 z).const_mul (1/20:ℝ))
    have he : (1/20:ℝ)*(((2:ℕ):ℝ)*z^((2:ℕ)-1)) = 1/10*z := by norm_num <;> ring
    rw [he] at h
    exact h
  have hconv : StrictConcaveOn ℝ coreAngles g := by
    apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _)
    · exact fun z hz => (hg z hz).continuousAt.continuousWithinAt
    intro z hz
    have h2 := hc.2 z hz
    have hd2 : DifferentiableAt ℝ (deriv f) z :=
      differentiableAt_of_deriv_ne_zero (ne_of_lt (lt_trans h2 (by norm_num)))
    have hv : HasDerivAt d (deriv (deriv f) z + (1/10:ℝ)) z := by
      have hh := hd2.hasDerivAt.add ((hasDerivAt_id z).const_mul (1/10:ℝ))
      convert hh using 1 <;> first | rfl | simp
    have he : deriv g =ᶠ[nhds z] d := by
      filter_upwards [isOpen_interior.mem_nhds hz] with t ht
      exact (hg t (interior_subset ht)).deriv
    have hq := (hv.congr_of_eventuallyEq he).deriv
    change deriv (deriv g) z < 0
    rw [hq]
    linarith
  have htan := local_tangent hconv.concaveOn hx hy (hg x hx)
  dsimp only [g,d,f] at htan
  have hi : angles ∈ nhds x := by
    change Set.Icc (0:ℝ) (Real.pi/2) ∈ nhds x
    apply Icc_mem_nhds
    · have := hx.1; linarith
    · have := hx.2; linarith only [this,Real.two_le_pi]
  have hz := (hm.isLocalMax hi).deriv_eq_zero
  rw [hz] at htan
  nlinarith only [htan]

theorem verified_model_angle_loss {x y : ℝ} (hx : x∈coreAngles) (hy : y∈coreAngles)
    (hm : IsMaxOn (phi modelRadius) angles x) :
    (1/20:ℝ)*(y-x)^2≤phi modelRadius x-phi modelRadius y :=
  weak_curvature_angular_loss (IntPoly.verified_weak_curvature
    ⟨certified_model_radius.1.le,certified_model_radius.2.le⟩) hx hy hm

#print axioms verified_model_angle_loss
end BidiscBohr.Original
