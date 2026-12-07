import WeakNumerics
import CoarseFamilyBound
import AnchorFinal

namespace BidiscBohr.Original
open Optim.BohrRadius Optim.BohrRadius.PositiveReal

theorem family_angle_tests : AngleTests := by
  intro r hr
  have hclosed : r ∈ Set.Icc lo hi := ⟨hr.1.le,hr.2.le⟩
  refine ⟨weak_concave (IntPoly.verified_weak_curvature hclosed),?_⟩
  intro θ hθ hout
  have hh := RawSector.strict_exterior hclosed hθ hout
  obtain ⟨η,hη,hηval⟩ := RawSector.near_one_witness hclosed
  exact ⟨η,hη,by linarith only [hh,hηval]⟩

theorem lower_endpoint_family : familyMaximum lo < 1 := by
  have hclosed : lo ∈ Set.Icc lo hi := ⟨le_rfl,endpoints_ordered.2.1.le⟩
  have hc := IntPoly.verified_weak_curvature hclosed
  have h := Anchor.verified_anchor
  apply weak_anchor_endpoint Anchor.Center.in_core hc _ h.1
    (h.2 (weak_concave hc).concaveOn (hc.1 _ Anchor.Center.in_core))
  intro θ hθ hout
  exact (RawSector.strict_exterior hclosed hθ hout).trans (by norm_num)

theorem certified_model_radius : modelRadius ∈ Set.Ioo lo hi := by
  refine ⟨?_,modelRadius_lt_hi⟩
  by_contra! h
  have hu : lo ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨endpoints_ordered.1,endpoints_ordered.2.1.trans endpoints_ordered.2.2⟩
  have hh := family_strictly_increasing.monotoneOn modelRadius_spec.1 hu h
  rw [modelRadius_spec.2] at hh
  exact lower_endpoint_family.not_ge hh

theorem unique_maximizer_at_model :
    ∃! θ : ℝ, θ ∈ angles ∧ phi modelRadius θ = familyMaximum modelRadius :=
  bracket_angle_unique family_uniform_envelope family_angle_tests certified_model_radius

/-- All parts of the opening statement concerning the explicit one-parameter family
are established. The precise remaining equivalence concerns every holomorphic
function on the unit bidisc. -/
theorem main_iff_universal_at_model : MainStatement ↔ HasPositiveRealBound modelRadius := by
  constructor
  · rintro ⟨_,_,_,_,heq,_⟩
    have e := heq modelRadius modelRadius_spec.1 modelRadius_spec.2
    exact bohrRadius_eq_modelRadius_iff.mp e.symm
  · intro hh
    have e := bohrRadius_eq_modelRadius_iff.mpr hh
    unfold MainStatement
    rw [e]
    exact ⟨certified_model_radius.1,certified_model_radius.2,modelRadius_spec.1,modelRadius_spec.2,
      fun r hr heq => family_strictly_increasing.injOn hr modelRadius_spec.1
        (heq.trans modelRadius_spec.2.symm), unique_maximizer_at_model⟩

#print axioms lower_endpoint_family
#print axioms certified_model_radius
#print axioms unique_maximizer_at_model
#print axioms main_iff_universal_at_model
end BidiscBohr.Original
