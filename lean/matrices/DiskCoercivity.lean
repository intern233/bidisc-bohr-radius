import PhaseArcCertificate

open scoped Matrix MatrixOrder ComplexOrder
namespace BidiscBohr.Certificate

/-- Homogenized disk inequality obtained by decomposing a point on its
diameter into nonnegative multiples of opposite unit circle points. -/
theorem disk_pencil {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (F : ℂ →ₗ[ℝ] Matrix ι ι ℂ)
    (hcircle : ∀ w : ℂ, ‖w‖=1 → (B+F w).PosSemidef)
    (d : ℝ) (z : ℂ) (hz : ‖z‖ ≤ d) : (d • B + F z).PosSemidef := by
  have hex : ∃ w : ℂ, ‖w‖=1 ∧ ‖z‖ • w = z := by
    by_cases h : z = 0
    · exact ⟨1, norm_one, by simp [h]⟩
    · refine ⟨‖z‖⁻¹ • z, ?_, ?_⟩
      · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
      · rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]
  obtain ⟨w,hw,hwz⟩ := hex
  let a := (d+‖z‖)/2
  let b := (d-‖z‖)/2
  have ha : 0 ≤ a := by dsimp [a]; linarith [norm_nonneg z]
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hab : a+b=d := by dsimp [a,b];ring
  have hab' : a-b=‖z‖ := by dsimp [a,b];ring
  have hs := ((hcircle w hw).smul ha).add ((hcircle (-w) (by simpa using hw)).smul hb)
  have he : a • (B+F w) + b • (B+F (-w)) = d • B + F z := by
    calc
      _ = (a+b) • B + (a-b) • F w := by
        simp only [map_neg, smul_add, smul_neg, add_smul, sub_smul]
        abel
      _ = _ := by rw [hab,hab',← map_smul,hwz]
  rwa [he] at hs

/-- The coercivity row at the center phase works on the entire allowed arc
once the rational square-root test supplies the stated distance bound. -/
theorem phase_coercivity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (F : ℂ →ₗ[ℝ] Matrix ι ι ℂ)
    (hcircle : ∀ w : ℂ, ‖w‖=1 → (B+F w).PosSemidef)
    (η γ : ℝ) (u u₀ : ℂ) (hd : ‖u-η • u₀‖ ≤ 1-η+γ) :
    ((B+F u) - (η • (B+F u₀) - γ • B)).PosSemidef := by
  have h := disk_pencil B F hcircle (1-η+γ) (u-η • u₀) hd
  convert h using 1
  simp only [smul_add,map_sub,map_smul,add_smul,sub_smul,one_smul]
  abel

end BidiscBohr.Certificate
