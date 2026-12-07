import ConjugatePlane
noncomputable section
namespace Bidisc.Agler
open ContinuousLinearMap Optim.BohrRadius
open scoped InnerProductSpace ComplexConjugate ComplexOrder

theorem conjugate_plane_action (A : PlaneEnd) (v : Plane) :
    planeConjugate A (conjugatePlane v)=conjugatePlane (A v) := by
  apply ext_inner_left ℂ
  intro x
  have e := planeConjugate_moment A (conjugatePlane x) v
  rw [conjugatePlane_twice] at e
  rw [e,WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  change conj ((A v).fst*conj (conj x.fst)+(A v).snd*conj (conj x.snd)) =
    conj (A v).fst*conj x.fst + conj (A v).snd*conj x.snd
  simp only [map_mul,map_add,Complex.conj_conj]

theorem conjugate_rotation (c s : ℝ) : planeConjugate (realRotation c s)=realRotation c s := by
  ext1 x
  have e := conjugate_plane_action (realRotation c s) (conjugatePlane x)
  rw [conjugatePlane_twice] at e
  rw [e]
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · change conj ((c:ℂ)*conj x.fst + (-(s:ℂ))*conj x.snd)=(c:ℂ)*x.fst+(-(s:ℂ))*x.snd
    simp only [map_add,map_neg,map_mul,Complex.conj_conj,Complex.conj_ofReal]
  · change conj ((s:ℂ)*conj x.fst + (c:ℂ)*conj x.snd)=(s:ℂ)*x.fst+(c:ℂ)*x.snd
    simp only [map_add,map_mul,Complex.conj_conj,Complex.conj_ofReal]

def reflectNode (p : DiscData) : DiscData := ⟨star p.val,by
  constructor
  · change ‖conj p.val.1‖<1;simpa using p.property.1
  · change ‖conj p.val.2‖<1;simpa using p.property.2⟩

theorem reflected_left_model {H : ℂ × ℂ → ℂ} {v : Plane} {W : ℂ × ℂ → PlaneEnd}
    (h : LeftPlaneModel H v W) : LeftPlaneModel (reflectScalar H) (conjugatePlane v) (reflectOperator W) := by
  intro p
  let q := reflectNode p
  obtain ⟨hol,ctr,V,hV,coef⟩ := h q
  refine ⟨reflected_analytic p.val hol,(planeConjugate_norm _).le.trans ctr,reflectionUnit V,?_,?_⟩
  · change planeConjugate (V:PlaneEnd)=1-discPencil p.val*planeConjugate (W q.val)
    change (V:PlaneEnd)=1-discPencil (star p.val)*W q.val at hV
    rw [hV,planeConjugate_sub,planeConjugate_one,planeConjugate_mul,planeConjugate_pencil,star_star]
  · change conj (H q)+1=2*⟪conjugatePlane v,planeConjugate (↑V⁻¹:PlaneEnd) (conjugatePlane v)⟫_ℂ
    rw [planeConjugate_moment]
    simpa only [map_add,map_mul,map_one,map_ofNat] using congrArg conj coef

theorem reflected_comparison {H : ℂ × ℂ → ℂ} {v : Plane} {F : ℂ × ℂ → PlaneEnd}
    {Q : PlaneEndˣ} {P : PlaneEnd} {t : ℝ} (h : PolarComparison H v Q P t F) :
    PolarComparison (reflectScalar H) (conjugatePlane v) (reflectionUnit Q) (planeConjugate P) t (reflectOperator F) := by
  obtain ⟨hz,ht,hv⟩ := h
  refine ⟨?_,?_,?_⟩
  · change planeConjugate (F (star 0))=_
    rw [star_zero,hz,planeConjugate_smul,planeConjugate_sub,planeConjugate_one]
  · change 2*(LinearMap.trace ℂ Plane (planeConjugate (F (star 0))).toLinearMap).re=t
    rw [star_zero,planeConjugate_trace,Complex.conj_re,ht]
  intro p
  let q := reflectNode p
  obtain ⟨hol,positive,R,hR,diff⟩ := hv q
  refine ⟨reflected_analytic p.val hol,?_,reflectionUnit R,?_,?_⟩
  · change 0≤planeConjugate (F q.val)+star (planeConjugate (F q.val))
    rw [← planeConjugate_star,← planeConjugate_add];exact planeConjugate_positive _ positive
  · change planeConjugate (R:PlaneEnd)=1-discPencil p.val*planeConjugate (Q:PlaneEnd)
    change (R:PlaneEnd)=1-discPencil (star p.val)*(Q:PlaneEnd) at hR
    rw [hR,planeConjugate_sub,planeConjugate_one,planeConjugate_mul,planeConjugate_pencil,star_star]
  · let B := (↑R⁻¹:PlaneEnd)*discPencil q.val*F q.val*(Q:PlaneEnd)*(↑R⁻¹:PlaneEnd)
    have prod : planeConjugate B = (↑(reflectionUnit R)⁻¹:PlaneEnd)*discPencil p.val*
        reflectOperator F p.val*(reflectionUnit Q:PlaneEnd)*(↑(reflectionUnit R)⁻¹:PlaneEnd) := by
      unfold B
      simp only [planeConjugate_mul,planeConjugate_pencil]
      have qv : star q.val=p.val := star_star _
      rw [qv];rfl
    rw [← prod,planeConjugate_moment]
    change (⟪conjugatePlane v,planeConjugate (↑R⁻¹:PlaneEnd) (conjugatePlane v)⟫_ℂ-1) -
      (conj (H q)-1)/2=2*conj ⟪v,B v⟫_ℂ
    rw [planeConjugate_moment]
    simpa only [map_sub,map_mul,map_div₀,map_one,map_ofNat] using congrArg conj diff

/-- The imaginary coordinate required by the paper. Coefficientwise
Schwarz reflection changes its sign and leaves both coordinate masses intact. -/
def stateY (v : Plane) := (2*conj v.fst*v.snd).im
theorem stateY_conjugate (v : Plane) : stateY (conjugatePlane v) = -stateY v := by
  change (2*conj (conj v.fst)*conj v.snd).im=-(2*conj v.fst*v.snd).im
  have e := Complex.conj_im (2*conj v.fst*v.snd)
  simpa only [map_mul,map_ofNat] using e

end Bidisc.Agler
#print axioms Bidisc.Agler.reflected_comparison
