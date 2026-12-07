import ReflectedComparison
noncomputable section
namespace Bidisc.Agler
open ContinuousLinearMap Optim.BohrRadius
open scoped InnerProductSpace ComplexConjugate ComplexOrder

structure SignedModel (H : ℂ × ℂ → ℂ) (c weight : ℕ → ℕ → ℂ) (θ t : ℝ) where
  scalar : ℂ × ℂ → ℂ
  coeff : ℕ → ℕ → ℂ
  support : ℕ → ℕ → ℂ
  v : Plane
  Q : PlaneEndˣ
  P : PlaneEnd
  W : ℂ × ℂ → PlaneEnd
  F : ℂ × ℂ → PlaneEnd
  mirrored : Bool
  scalar_choice : scalar=if mirrored then reflectScalar H else H
  germ : HasBidiscCoefficients scalar coeff
  term_norm : ∀ j k, ‖coeff j k‖=‖c j k‖
  support_norm : ∀ j k, ‖support j k‖=‖weight j k‖
  weights : ∀ j k, (support j k*coeff j k).re=(weight j k*c j k).re
  norm_state : ‖v‖=1
  sign : stateY v≤0
  value : (Q:PlaneEnd)=realRotation (Real.cos θ) (Real.sin θ)
  positive : P.IsPositive
  transfer : LeftPlaneModel scalar v W
  base : W 0=P*(Q:PlaneEnd)
  defect : PolarComparison scalar v Q P t F

theorem signed_model_of_gauge {H : ℂ × ℂ → ℂ} {c : ℕ → ℕ → ℂ} (hc : HasBidiscCoefficients H c)
    (weight : ℕ → ℕ → ℂ) {v : Plane} (hn : ‖v‖=1) {Q : PlaneEndˣ} {P : PlaneEnd}
    {W F : ℂ × ℂ → PlaneEnd} {θ t : ℝ} (hrot : (Q:PlaneEnd)=realRotation (Real.cos θ) (Real.sin θ))
    (hpos : P.IsPositive) (hm : LeftPlaneModel H v W) (hz : W 0=P*(Q:PlaneEnd))
    (hh : PolarComparison H v Q P t F) : Nonempty (SignedModel H c weight θ t) := by
  by_cases hs : stateY v≤0
  · exact ⟨⟨H,c,weight,v,Q,P,W,F,false,rfl,hc,fun _ _ => rfl, fun _ _ => rfl,fun _ _ => rfl,
      hn,hs,hrot,hpos,hm,hz,hh⟩⟩
  · have rot : (reflectionUnit Q:PlaneEnd)=realRotation (Real.cos θ) (Real.sin θ) := by
      change planeConjugate (Q:PlaneEnd)=_;rw [hrot,conjugate_rotation]
    have base : reflectOperator W 0=planeConjugate P*(reflectionUnit Q:PlaneEnd) := by
      change planeConjugate (W (star 0))=_
      rw [star_zero,hz,planeConjugate_mul];rfl
    have pos := (planeConjugate P).nonneg_iff_isPositive.mp
      (planeConjugate_positive P (P.nonneg_iff_isPositive.mpr hpos))
    refine ⟨⟨reflectScalar H,fun j k => conj (c j k),fun j k => conj (weight j k),
      conjugatePlane v,reflectionUnit Q,planeConjugate P,reflectOperator W,reflectOperator F,true,rfl,
      reflected_coefficients hc,fun j k => Complex.norm_conj _,fun j k => Complex.norm_conj _,?_,
      (conjugatePlane_norm _).trans hn,by rw [stateY_conjugate];linarith only [lt_of_not_ge hs],
      rot,pos,reflected_left_model hm,base,reflected_comparison hh⟩⟩
    intro j k
    rw [← map_mul,Complex.conj_re]
end Bidisc.Agler
#print axioms Bidisc.Agler.signed_model_of_gauge
