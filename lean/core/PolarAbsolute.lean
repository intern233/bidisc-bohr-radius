import PlaneTrace
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

noncomputable section
namespace Bohr135.Bootstrap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [CompleteSpace E]

theorem positive_factor_eq_abs (T R : E →L[ℂ] E) (U : E ≃ₗᵢ[ℂ] E) (hR : R.IsPositive)
    (hT : T=U.toContinuousLinearEquiv.toContinuousLinearMap*R) : CFC.abs T=R := by
  let V := U.toContinuousLinearEquiv.toContinuousLinearMap
  have hV : star V*V=1 := by
    change ContinuousLinearMap.adjoint U.toContinuousLinearEquiv.toContinuousLinearMap * V=1
    rw [U.adjoint_eq_symm]
    ext x
    exact U.symm_apply_apply x
  have hr : 0≤R := R.nonneg_iff_isPositive.mpr hR
  rw [CFC.abs,CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg _) hr,hT,star_mul,hr.star_eq]
  change R*R=R*star V*(V*R)
  calc
    R*R = R*(star V*V)*R := by rw [hV,mul_one]
    _ = _ := by simp only [mul_assoc]

theorem trace_defect_compression (T : E →L[ℂ] E) (hT : ‖T‖≤1)
    (hdim : Module.finrank ℂ E=2) (e : OrthonormalBasis (Fin 2) ℂ E)
    {p δ : ℝ} (hδ : δ<404/100000000) (hp : 414/1000≤p) (hq : p≤586/1000)
    (hres : 2*(7/2000)*(p*(1-‖T (e 0)‖^2)+(1-p)*(1-‖T (e 1)‖^2))≤δ) :
    let t := (LinearMap.trace ℂ E (1-CFC.abs T).toLinearMap).re
    ∃ U : E ≃ₗᵢ[ℂ] E, T=U.toContinuousLinearEquiv.toContinuousLinearMap*CFC.abs T ∧
      0≤t ∧ ‖T-U.toContinuousLinearEquiv.toContinuousLinearMap‖≤t ∧
      t≤δ/(2*(414/1000)*(7/2000)*(1+998/1000)) := by
  obtain ⟨U,R,t,hp',htr,he,ht,hU,hδ'⟩ := plane_trace_defect T hT hdim e hδ hp hq hres
  rw [positive_factor_eq_abs T R U hp' htr,← he]
  exact ⟨U,htr,ht,hU,hδ'⟩

#print axioms trace_defect_compression
end Bohr135.Bootstrap
