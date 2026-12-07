import RawGlobal
import ExteriorCover
import Sector0to8Raw
import Sector0to8Proof
import Sector8to9Raw
import Sector8to9Proof
import Sector9to10Raw
import Sector9to10Proof
import Sector10to11Raw
import Sector10to11Proof
import Sector11to12Raw
import Sector11to12Proof
import Sector12to16Raw
import Sector12to16Proof
import Sector16to32Raw
import Sector16to32Proof

namespace BidiscBohr.RawSector
open Bohr135.Sector Original

theorem max_at_30282 : familyMaximum (15141/50000:ℝ) < 1 := by
  have h := family_max_raw
    Sector0to8.valid Sector0to8.rawVerified
    Sector8to9.valid Sector8to9.rawVerified
    Sector9to10.valid Sector9to10.rawVerified
    Sector10to11.valid Sector10to11.rawVerified
    Sector11to12.valid Sector11to12.rawVerified
    Sector12to16.valid Sector12to16.rawVerified
    Sector16to32.valid Sector16to32.rawVerified
  simpa [rQ] using h

theorem modelRadius_gt_30282 : (15141/50000:ℝ) < modelRadius := by
  by_contra! h
  have hr : (15141/50000:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hm := family_strictly_increasing.monotoneOn modelRadius_spec.1 hr h
  rw [modelRadius_spec.2] at hm
  exact max_at_30282.not_ge hm

theorem strict_exterior {r θ : ℝ} (hr : r ∈ Set.Icc lo hi)
    (hθ : θ ∈ angles) (hout : θ ∉ coreAngles) : phi r θ < 99997/100000 := by
  exact exterior_cover
    Sector0to8.valid Sector0to8.actualChecks
    Sector8to9.valid Sector8to9.actualChecks
    Sector9to10.valid Sector9to10.actualChecks
    Sector10to11.valid Sector10to11.actualChecks
    Sector12to16.valid Sector12to16.actualChecks
    Sector16to32.valid Sector16to32.actualChecks hr hθ hout

theorem maximizing_angle_in_core {r θ : ℝ} (hr : r ∈ Set.Icc lo hi)
    (hθ : θ ∈ angles) (hmax : ∀ x ∈ angles, phi r x ≤ phi r θ) : θ ∈ coreAngles := by
  by_contra hout
  obtain ⟨x,hx,hval⟩ := near_one_witness hr
  have ho := strict_exterior hr hθ hout
  linarith only [ho,hval,hmax x hx]

theorem angle_of_curvature
    (h : ∀ r ∈ Set.Ioo lo hi, InnerCurvature r) : AngleTests := by
  apply angleTests_of_estimates h
  intro r hr θ hθ hout
  have hh := strict_exterior ⟨hr.1.le,hr.2.le⟩ hθ hout
  obtain ⟨x,hx,hm⟩ := near_one_witness ⟨hr.1.le,hr.2.le⟩
  exact ⟨x,hx,by linarith only [hh,hm]⟩

theorem lower_of_curvature_and_anchor {x : ℝ} (hx : x ∈ coreAngles)
    (curv : InnerCurvature lo) (hval : phi lo x ≤ 1 - 6/(10:ℝ)^62)
    (hslope : |deriv (phi lo) x| ≤ 1/(10:ℝ)^31) : familyMaximum lo < 1 := by
  apply lower_endpoint_of_anchor hx curv _ (anchor_margin_sufficient hval hslope)
  intro y hy hout
  have ho := strict_exterior ⟨le_rfl,endpoints_ordered.2.1.le⟩ hy hout
  linarith only [ho]

#print axioms modelRadius_gt_30282
#print axioms strict_exterior
#print axioms maximizing_angle_in_core
#print axioms lower_of_curvature_and_anchor
end BidiscBohr.RawSector
