import SignedDifferenceGerm
import SignedEquality
import FamilyConclusion
import EqualityGap
import AngularSeries

noncomputable section
namespace BidiscBohr.SupportLayers
open Bidisc.Agler Bohr135.Polar Optim.BohrRadius Original
open scoped Matrix.Norms.L2Operator
variable {H : ℂ × ℂ → ℂ} {coeff weight : ℕ → ℕ → ℂ} {θ t : ℝ}

def signedMass (M : SignedModel H coeff weight θ t) (r : ℝ) := ∑' d,weightedMass (normalizedCoeff M) r d
def polarMass (M : SignedModel H coeff weight θ t) (r : ℝ) := ∑' d,weightedMass (signedPolar M) r d

theorem signed_polar_mass_bounds (M : SignedModel H coeff weight θ t) (hθ : θ∈angles) {r : ℝ}
    (hr : r∈Set.Ioo (0:ℝ) 1) (hR : r≤(Support.R:ℝ)) :
    signedMass M r ≤ polarMass M r+t*(2149/1000) ∧
    2*polarMass M r+(r^2*Real.sin θ*(Real.cos θ)^2)*
      ((leftU (Real.cos θ) (Real.sin θ) M.v)^2+(leftQ (Real.cos θ) (Real.sin θ) M.v)^2) ≤ phi r θ := by
  let u := leftU (Real.cos θ) (Real.sin θ) M.v
  let q := leftQ (Real.cos θ) (Real.sin θ) M.v
  have hS : 0≤Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
  have hP := polar_mass_gap θ u q r hr.1.le hR hS (signed_matrix_bloch M).2.2.2
  have hC := (central_mass_hasSum hr hθ).tsum_eq
  have hp := hP.2
  rw [hC] at hp
  have hd := weighted_tail (SC.angleU θ) (SC.angleU_norm θ).le (planeState M.v) (signed_matrix_bloch M).1.le
    (signed_matrix_analytic M) (signed_matrix_accretive M) (signed_matrix_base M).1 (signed_difference_germ M)
    hr.1.le hR 0
  let D := fun j k => signedPolar M j k-normalizedCoeff M j k
  have hdB : (∑' j,weightedMass D r j)≤t*(2149/1000) := hd.2.2.trans_eq (congrArg (fun x : ℝ => x*(2149/1000)) (signed_matrix_base M).2)
  have hm : Summable (weightedMass (signedPolar M) r) := hP.1
  have hsum := hm.add hd.1
  have hl (n : ℕ) : weightedMass (normalizedCoeff M) r n ≤ weightedMass (signedPolar M) r n+weightedMass D r n := by
    simpa only [D,sub_sub_cancel] using weightedMass_sub_le (signedPolar M) D hr.1.le n
  have ha := hsum.of_nonneg_of_le (fun d => mul_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _) (pow_nonneg hr.1.le d)) hl
  have ht := ha.tsum_le_tsum hl hsum
  rw [hm.tsum_add hd.1] at ht
  refine ⟨ht.trans (add_le_add (le_refl _) hdB),?_⟩
  change 2*(∑' d,weightedMass (polarModelCoeff (Real.cos θ) (Real.sin θ) u q) r d)+(r^2*Real.sin θ*(Real.cos θ)^2)*(u^2+q^2) ≤ phi r θ
  linarith only [hp]

private theorem modelBoundUpper : modelRadius≤(Support.R:ℝ) :=
  certified_model_radius.2.le.trans (by norm_num [hi,lowerNumerator,Support.R])

theorem signed_trace_threshold (M : SignedModel H coeff weight θ t) (hθ : θ∈angles) (hε : 0≤t)
    (strict : signedMass M modelRadius + t/20000 ≤ familyMaximum modelRadius/2)
    (winner : 1 ≤ 2*signedMass M modelRadius) :
    t=0 ∧ phi modelRadius θ=familyMaximum modelRadius ∧ ∀ p : DiscData, M.scalar p.val=1+2*hTheta θ p.val := by
  have rt := modelRadius_spec.1
  have hmax := modelRadius_spec.2
  have hz : t=0 := by linarith only [strict,winner,hmax,hε]
  obtain ⟨pb,gap⟩ := signed_polar_mass_bounds M hθ rt modelBoundUpper
  obtain ⟨ψ,_,hψ,hbound⟩ := family_attains family_uniform_envelope rt
  have θle := (hbound hθ).trans_eq hψ
  let u := leftU (Real.cos θ) (Real.sin θ) M.v
  let q := leftQ (Real.cos θ) (Real.sin θ) M.v
  have hs : 0≤Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
  have nonneg : 0≤(modelRadius^2*Real.sin θ*(Real.cos θ)^2)*(u^2+q^2) := by positivity
  have pe : phi modelRadius θ=familyMaximum modelRadius := by
    apply le_antisymm θle
    linarith only [pb,winner,gap,nonneg,hmax,hz]
  have hin := RawSector.maximizing_angle_in_core (r:=modelRadius) (θ:=θ)
    ⟨certified_model_radius.1.le,certified_model_radius.2.le⟩ hθ (fun x hx => (hbound hx).trans_eq (hψ.trans pe.symm))
  have hs₀ := Curvature.domain_trig (Curvature.core_subset_domain hin)
  have sp : 0<modelRadius^2*Real.sin θ*(Real.cos θ)^2 := mul_pos (mul_pos (sq_pos_of_pos rt.1) (by linarith only [hs₀.1]))
    (sq_pos_of_pos (by linarith only [hs₀.2]))
  have x : (modelRadius^2*Real.sin θ*(Real.cos θ)^2)*(u^2+q^2) ≤ 0 := by
    linarith only [pb,winner,gap,θle,hmax,hz]
  have z := nonpos_of_mul_nonpos_right x sp
  have hu : u=0 := by nlinarith only [z,sq_nonneg u,sq_nonneg q]
  have hq : q=0 := by nlinarith only [z,sq_nonneg u,sq_nonneg q]
  exact ⟨hz,pe,fun p => ((signed_exact_polar M hz).2 p).2.trans
    (by rw [left_polar_of_center θ M.v M.norm_state M.sign hu hq p])⟩

end BidiscBohr.SupportLayers
#print axioms BidiscBohr.SupportLayers.signed_polar_mass_bounds
#print axioms BidiscBohr.SupportLayers.signed_trace_threshold
