import FamilyEnvelope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace BidiscBohr.Original
open Optim.BohrRadius

/-- The quantitative angular curvature statement checked in the paper on its
inner angle interval. The first derivative is taken on the full real line. -/
def InnerCurvature (r : ℝ) : Prop :=
  (∀ x ∈ coreAngles, DifferentiableAt ℝ (phi r) x) ∧
  ∀ x ∈ interior coreAngles, deriv (deriv (phi r)) x < -(19/50 : ℝ)

private theorem tangent_bound {g : ℝ → ℝ} {D : Set ℝ} (hg : ConcaveOn ℝ D g)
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

theorem inner_tangent {r x y : ℝ} (hc : InnerCurvature r)
    (hx : x ∈ coreAngles) (hy : y ∈ coreAngles) :
    phi r y ≤ phi r x + (deriv (phi r) x)^2/(19/25 : ℝ) := by
  let f := phi r
  let g (t : ℝ) := f t + (19/100:ℝ)*t^2
  let d (t : ℝ) := deriv f t + (19/50:ℝ)*t
  have hg (z : ℝ) (hz : z ∈ coreAngles) : HasDerivAt g (d z) z := by
    have h := ((hc.1 z hz).hasDerivAt).add ((hasDerivAt_pow 2 z).const_mul (19/100:ℝ))
    have he : (19/100:ℝ)*(((2:ℕ):ℝ)*z^((2:ℕ)-1)) = 19/50*z := by norm_num <;> ring
    rw [he] at h
    exact h
  have hconv : StrictConcaveOn ℝ coreAngles g := by
    apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _)
    · exact fun z hz => (hg z hz).continuousAt.continuousWithinAt
    intro z hz
    have h2 := hc.2 z hz
    have hd2 : DifferentiableAt ℝ (deriv f) z :=
      differentiableAt_of_deriv_ne_zero (ne_of_lt (lt_trans h2 (by norm_num)))
    have hv : HasDerivAt d (deriv (deriv f) z + (19/50:ℝ)) z := by
      have hh := hd2.hasDerivAt.add ((hasDerivAt_id z).const_mul (19/50:ℝ))
      convert hh using 1 <;> first | rfl | simp
    have he : deriv g =ᶠ[nhds z] d := by
      filter_upwards [isOpen_interior.mem_nhds hz] with t ht
      exact (hg t (interior_subset ht)).deriv
    have hq := (hv.congr_of_eventuallyEq he).deriv
    change deriv (deriv g) z < 0
    rw [hq]
    linarith
  have htan := tangent_bound hconv.concaveOn hx hy (hg x hx)
  dsimp only [g,d,f] at htan
  nlinarith only [htan,sq_nonneg (deriv (phi r) x - (19/50:ℝ)*(y-x))]

theorem lower_endpoint_of_anchor {x : ℝ} (hx : x ∈ coreAngles)
    (curv : InnerCurvature lo)
    (outside : ∀ y ∈ angles, y ∉ coreAngles → phi lo y < 1)
    (hvalue : phi lo x + (deriv (phi lo) x)^2/(19/25 : ℝ) < 1) :
    familyMaximum lo < 1 := by
  have hr : lo ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨endpoints_ordered.1,endpoints_ordered.2.1.trans endpoints_ordered.2.2⟩
  obtain ⟨θ,hθ,heq,_⟩ := family_attains family_uniform_envelope hr
  rw [← heq]
  by_cases hin : θ ∈ coreAngles
  · exact (inner_tangent curv hx hin).trans_lt hvalue
  · exact outside θ hθ hin

theorem anchor_margin_sufficient {x : ℝ}
    (hval : phi lo x ≤ 1-6/(10:ℝ)^62)
    (hslope : |deriv (phi lo) x| ≤ 1/(10:ℝ)^31) :
    phi lo x + (deriv (phi lo) x)^2/(19/25 : ℝ) < 1 := by
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hslope 2
  rw [sq_abs] at hsq
  linarith only [hval,hsq]

/-- Strict curvature and the explicit outer-region comparison suffice for the
maximizer's uniqueness; this is independent of the 62-digit endpoint checks. -/
theorem angleTests_of_estimates
    (curv : ∀ r ∈ Set.Ioo lo hi, InnerCurvature r)
    (outside : ∀ r ∈ Set.Ioo lo hi, ∀ θ ∈ angles, θ ∉ coreAngles →
      ∃ η ∈ angles, phi r θ < phi r η) : AngleTests := by
  intro r hr
  refine ⟨strictConcaveOn_of_deriv2_neg (convex_Icc _ _) ?_ ?_, outside r hr⟩
  · exact fun x hx => ((curv r hr).1 x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact ((curv r hr).2 x hx).trans (by norm_num)


/-- The two secants on a concave neighborhood give a derivative certificate
without differentiating the individual Fourier/Taylor coefficients. -/
theorem secants_bound_derivative {g : ℝ → ℝ} {S : Set ℝ} (hg : ConcaveOn ℝ S g)
    {l x u M : ℝ} (hl : l ∈ S) (hx : x ∈ S) (hu : u ∈ S)
    (hlx : l<x) (hxu : x<u) (hder : DifferentiableAt ℝ g x)
    (hleft : g x - g l ≤ M*(x-l)) (hright : -M*(u-x) ≤ g u-g x) :
    |deriv g x| ≤ M := by
  have a := tangent_bound hg hx hl hder.hasDerivAt
  have b := tangent_bound hg hx hu hder.hasDerivAt
  apply abs_le.mpr
  constructor
  · exact (le_of_mul_le_mul_right (show (-M)*(u-x) ≤ (deriv g x)*(u-x) by linarith only [hright,b])
      (sub_pos.mpr hxu))
  · exact (le_of_mul_le_mul_right (show deriv g x*(x-l) ≤ M*(x-l) by nlinarith only [hleft,a])
      (sub_pos.mpr hlx))


/-- A rational separation of half-angle parameters supplies an exact
separation of their angles for the secant certificate near its anchor. -/
theorem angle_gap_of_halfAngle {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 9/25) :
    (7/4:ℝ)*(v-u) ≤ 2*Real.arctan v - 2*Real.arctan u := by
  let f (x : ℝ) := 2*Real.arctan x
  have hd (x : ℝ) : HasDerivAt f (2*(1/(1+x^2))) x := (Real.hasDerivAt_arctan x).const_mul 2
  apply (convex_Icc (0:ℝ) (9/25)).mul_sub_le_image_sub_of_le_deriv (f := f)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
    u ⟨hu,huv.trans hv⟩ v ⟨hu.trans huv,hv⟩ huv
  intro x hx
  rw [(hd x).deriv,mul_one_div,le_div_iff₀ (by positivity)]
  obtain ⟨h0,h9⟩ := interior_subset hx
  have hsq := pow_le_pow_left₀ h0 h9 2
  nlinarith only [hsq]

#print axioms inner_tangent
#print axioms lower_endpoint_of_anchor
end BidiscBohr.Original
