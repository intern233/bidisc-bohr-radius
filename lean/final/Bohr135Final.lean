import CertificateConclusion
import PolarTerminal
import PhaseTargetBridge
import OriginalSignedBranch
import PageTwelveInputs
import SingleDirectionBound
import StrictEquality
import SmallWitness
import EndpointDepth

open scoped ComplexOrder MatrixOrder
open BidiscBohr BidiscBohr.Original BidiscBohr.SupportLayers
open BidiscBohr.Certificate.Frozen Bohr135.Sector Bohr135.Polar
open Optim.BohrRadius Optim.BohrRadius.PositiveReal Bidisc.Agler Bidisc.CoeffGram

noncomputable section
namespace Bohr135.Final

/-- Unconditional proof of the exact Bohr radius of the bidisc D² (Problem 135),
establishing the 62-digit rational enclosure, the unique root of max_θ Φ(r, θ) = 1,
and the unique maximizer angle θ_*. -/
theorem bohr135_main_statement : MainStatement :=
  main_of_phase_and_terminal verified_phase_alternative terminal_numerics

/-- Unconditional Page 2/5 degree-10 SDP lower bound: 4192 / 13843 ≤ K₂. -/
theorem bohr135_degree10_lower_bound : (4192 : ℝ) / 13843 ≤ bohrRadius :=
  radius_of_one_direction verified_ZInvariant verified_original_residual_dir0.posSemidef
    (fun k => (all_original_cubes_dir0 k).posSemidef)

private theorem near_witness_unconditional
    {H : Pt → ℂ} {a : Coeff} (hH : Normalized H) (ha : HasBidiscCoefficients H a)
    {ε : ℝ} (hε : ε ≤ 1 / 1000000000) (near : 1 - ε ≤ ∑' n, modelRadius ^ n * actualMass a n) :
    Nonempty (WinnerData H a) := by
  have hwin := (near_implies_winning hH ha hε near).le
  obtain ⟨G, b, _, hb, hn, ⟨u, v, hu, hv, he, _⟩, K, L, hK, hL, j⟩ :=
    oriented_winner_of_phase_alternative verified_phase_alternative hH ha hwin
  let _ := hK
  let _ := hL
  obtain ⟨J, hj⟩ := j
  obtain ⟨θ, t, α, β, hθ, hθ', ht, hsmall, hReduce, hα, hβ, M, hN, _, _⟩ :=
    J.signed_of_strong_with_reduction hb (fun _ _ => 0) hj
  refine ⟨⟨G, b, θ, t, α, β, hα, hβ, ⟨u, v, hu, hv, he⟩, ⟨hθ, hθ'⟩, ht, hsmall, M,
    fun j k => (hN j k).trans (hn j k), ?_⟩⟩
  intro hz
  obtain ⟨e, f, he', hf', h₁, h₂, h₃⟩ := hReduce hz
  exact ⟨K, L, hK, hL, J, e, f, he', hf', h₁, h₂, h₃⟩

/-- Unconditional Page 12 exact equality characterization for normalized positive-real H. -/
theorem bohr135_page12_positive_equality
    {H : Pt → ℂ} {a : Coeff} (hH : Normalized H) (ha : HasBidiscCoefficients H a) :
    (∑' d, modelRadius ^ d * actualMass a d) = 1 ↔
      ∃ θ ∈ angles, phi modelRadius θ = familyMaximum modelRadius ∧ CenteredOrbit H θ := by
  have hm : SignedMarginAtModel := margin_at_model_of_terminal terminal_numerics
  constructor
  · intro h
    obtain ⟨w⟩ := near_witness_unconditional hH ha (ε := 0) (by norm_num) (by simpa only [sub_zero] using h.ge)
    have hd := hm w.M w.hθ w.ht w.hsmall
    have hnear : 1 ≤ 2 * signedMass w.M modelRadius := h.ge.trans_eq (signed_original_mass w.M w.norms modelRadius)
    obtain ⟨_, eq, orb⟩ := signed_trace_threshold w.M w.hθ w.ht (by linarith only [hd, w.ht]) hnear
    obtain ⟨u, v, hu, hv, hG⟩ := w.hr
    exact ⟨w.θ, w.hθ, eq, original_centered_orbit u v hu hv hG w.α w.β w.hα w.hβ w.M orb⟩
  · rintro ⟨θ, hθ, hφ, hO⟩
    exact (original_mass_of_orbit ha hθ hO modelRadius_spec.1).trans (hφ.trans modelRadius_spec.2)

/-- Unconditional Page 12 quantitative stability for near-extremal H. -/
theorem bohr135_page12_stability
    {H : Pt → ℂ} {a : Coeff} (hH : Normalized H) (ha : HasBidiscCoefficients H a)
    {ε : ℝ} (hpos : 0 < ε) (hε : ε ≤ 1 / 1000000000)
    (near : 1 - ε ≤ ∑' d, modelRadius ^ d * actualMass a d) :
    ∃ w : WinnerData H a, let θ := w.θ
      let u := leftU (Real.cos θ) (Real.sin θ) w.M.v
      let q := leftQ (Real.cos θ) (Real.sin θ) w.M.v
      θ ∈ coreAngles ∧ w.t ≤ 10000 * ε ∧ 1 - 2 * polarMass w.M modelRadius ≤ 43001 * ε ∧
      ∀ x ∈ angles, phi modelRadius x = familyMaximum modelRadius →
        |θ - x| < 480 * Real.sqrt ε ∧ Real.sqrt (u ^ 2 + q ^ 2) < 1500 * Real.sqrt ε := by
  have hm : SignedMarginAtModel := margin_at_model_of_terminal terminal_numerics
  obtain ⟨w⟩ := near_witness_unconditional hH ha hε near
  exact ⟨w, signed_stability_of_weak_loss w.M w.hθ w.ht hpos (by convert hε using 1; norm_num)
    (near.trans_eq (signed_original_mass w.M w.norms modelRadius)) (hm w.M w.hθ w.ht w.hsmall)
    (fun _ hx _ hy hmax => verified_model_angle_loss hx hy hmax)⟩

#print axioms bohr135_main_statement
#print axioms bohr135_degree10_lower_bound
#print axioms bohr135_page12_positive_equality
#print axioms bohr135_page12_stability
#print axioms BidiscBohr.Strict.original_equality_iff
#print axioms BidiscBohr.SmallWitness.explicit_witness_303
#print axioms BidiscBohr.Anchor.Center.explicit_upper_150

end Bohr135.Final
