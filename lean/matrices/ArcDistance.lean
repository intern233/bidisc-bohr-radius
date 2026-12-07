import PhaseArcGeometry

namespace BidiscBohr.Certificate

theorem slope_sq_left {x y c : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyc : y ≤ c) :
    (y-c)^2/(1+y^2) ≤ (x-c)^2/(1+x^2) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  obtain ⟨h,hh,rfl⟩ := le_iff_exists_nonneg_add.mp hxy
  obtain ⟨k,hk,rfl⟩ := le_iff_exists_nonneg_add.mp hyc
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem slope_sq_right {c x y : ℝ} (hc : 0 ≤ c) (hcx : c ≤ x) (hxy : x ≤ y) :
    (x-c)^2/(1+x^2) ≤ (y-c)^2/(1+y^2) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  obtain ⟨h,hh,rfl⟩ := le_iff_exists_nonneg_add.mp hcx
  obtain ⟨k,hk,rfl⟩ := le_iff_exists_nonneg_add.mp hxy
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem phaseDistance_formula (η t c : ℝ) :
    (phasePoint t - η • phasePoint c).normSq =
      (1-η)^2 + (4*η/(1+c^2))*((t-c)^2/(1+t^2)) := by
  have ht : 0 < 1+t*t := by nlinarith [sq_nonneg t]
  have hc : 0 < 1+c*c := by nlinarith [sq_nonneg c]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.smul_re,
    Complex.smul_im,smul_eq_mul,phasePoint]
  rw [show 1+c^2=1+c*c by ring,show 1+t^2=1+t*t by ring]
  field_simp
  ring

/-- A rational bound for the two endpoint distances controls the entire
arc, providing the radius assumption in phase_coercivity. -/
theorem phaseDistance_endpoints {a b c t η H : ℝ} (ha : 0 ≤ a)
    (hac : a ≤ c) (hcb : c ≤ b) (hat : a ≤ t) (htb : t ≤ b)
    (hη : 0 ≤ η) (hH : 0 ≤ H)
    (hA : (phasePoint a-η • phasePoint c).normSq ≤ H^2)
    (hB : (phasePoint b-η • phasePoint c).normSq ≤ H^2) :
    ‖phasePoint t-η • phasePoint c‖ ≤ H := by
  have hc : 0 ≤ c := ha.trans hac
  have hfac : 0 ≤ 4*η/(1+c^2) := by positivity
  have hsq : (phasePoint t-η • phasePoint c).normSq ≤ H^2 := by
    rw [phaseDistance_formula] at hA hB ⊢
    rcases le_total t c with h|h
    · exact (add_le_add_right (mul_le_mul_of_nonneg_left (slope_sq_left ha hat h) hfac) _).trans hA
    · exact (add_le_add_right (mul_le_mul_of_nonneg_left (slope_sq_right hc h htb) hfac) _).trans hB
  rw [Complex.normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg (phasePoint t-η • phasePoint c)]

end BidiscBohr.Certificate
