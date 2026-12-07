import PlaneCoordinates
import JointGaugeSign
import SignedResolvent

noncomputable section
namespace BidiscBohr.SupportLayers
open Bidisc.Agler Bohr135.Polar Optim.BohrRadius ContinuousLinearMap
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

variable {H : ℂ × ℂ → ℂ} {coeff weight : ℕ → ℕ → ℂ} {θ t : ℝ}
abbrev matrixDefect (M : SignedModel H coeff weight θ t) (p : ℂ × ℂ) := planeCoordinates (M.F p)

theorem signed_matrix_analytic (M : SignedModel H coeff weight θ t) :
    AnalyticOn ℂ (matrixDefect M) unitBidisc := by
  intro p hp
  exact ((planeCoordinatesL.analyticAt _).comp (f:=M.F) (M.defect.2.2 ⟨p,hp⟩).1).analyticWithinAt

theorem signed_matrix_accretive (M : SignedModel H coeff weight θ t) (p : ℂ × ℂ) (hp : p ∈ unitBidisc) :
    (matrixDefect M p + star (matrixDefect M p)).PosSemidef := by
  have h := coordinates_nonneg _ (M.defect.2.2 ⟨p,hp⟩).2.1
  simpa only [map_add,map_star] using h

private theorem plane_center_positive (M : SignedModel H coeff weight θ t) : 0≤M.F 0 := by
  have hh : star (M.F 0)=M.F 0 := by
    have hP : IsSelfAdjoint (1-M.P) := (IsSelfAdjoint.one PlaneEnd).sub M.positive.isSelfAdjoint
    have hR : IsSelfAdjoint (((1/2:ℝ):ℂ)) := Complex.conj_ofReal _
    have h' := (hR.smul hP).star_eq
    have e := RCLike.real_smul_eq_coe_smul (K:=ℂ) (1/2:ℝ) (1-M.P)
    exact (congrArg star (M.defect.1.trans e)).trans (h'.trans (M.defect.1.trans e).symm)
  have h := (M.defect.2.2 (⟨0,by exact ⟨by norm_num,by norm_num⟩⟩ : DiscData)).2.1
  change 0≤M.F 0+star (M.F 0) at h
  rw [hh,←two_smul ℝ] at h
  have hh' := smul_nonneg (show (0:ℝ)≤1/2 by norm_num) h
  rwa [smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul] at hh'

theorem signed_matrix_base (M : SignedModel H coeff weight θ t) :
    (matrixDefect M (0,0)).PosSemidef ∧ 2*(matrixDefect M (0,0)).trace.re=t := by
  exact ⟨coordinates_nonneg _ (plane_center_positive M),by rw [matrixDefect,coordinates_trace];exact M.defect.2.1⟩

theorem signed_matrix_bloch (M : SignedModel H coeff weight θ t) :
    let v := planeState M.v
    let u₀ := leftU (Real.cos θ) (Real.sin θ) M.v
    let q₀ := leftQ (Real.cos θ) (Real.sin θ) M.v
    ‖v‖=1 ∧ (cross (v 0) (v 1)).im≤0 ∧ u₀^2+q₀^2=(tau (v 0) (v 1))^2+(cross (v 0) (v 1)).re^2 ∧
    u₀^2+q₀^2≤1 := by
  dsimp only
  refine ⟨(planeState.norm_map _).trans M.norm_state,M.sign,?_,?_⟩
  · change (u _ _ _ _)^2+(q _ _ _ _)^2=(tau M.v.fst M.v.snd)^2+(cross M.v.fst M.v.snd).re^2
    simp only [u,q,tau,leftRight_cross,Complex.neg_re,Complex.conj_re,(leftRight_norms _).1,(leftRight_norms _).2]
    linear_combination ((‖M.v.fst‖^2-‖M.v.snd‖^2)^2+(cross M.v.fst M.v.snd).re^2)*(Real.cos_sq_add_sin_sq θ)
  · have hn : ‖(leftRightState M.v).fst‖^2+‖(leftRightState M.v).snd‖^2=1 := by
      rw [(leftRight_norms _).1,(leftRight_norms _).2,←WithLp.prod_norm_sq_eq_of_L2,M.norm_state];norm_num
    have h := bloch_identity _ _ (Real.cos_sq_add_sin_sq θ) _ _ hn
    change (u _ _ _ _)^2+(q _ _ _ _)^2≤1
    nlinarith only [h,sq_nonneg (cross (leftRightState M.v).fst (leftRightState M.v).snd).im]

/-- The `bidiscProduct` used by the signed support calculation is exactly
the difference between the rotated unitary resolvent and the same scalar
function, with the paper's normalized half factor. -/
theorem signed_matrix_difference (M : SignedModel H coeff weight θ t) (p : ℂ × ℂ) (hp : p ∈ unitBidisc) :
    bidiscProduct (SC.angleU θ) (planeState M.v) (matrixDefect M) p =
      leftPolarValue (Real.cos θ) (Real.sin θ) M.v p - (M.scalar p-1)/2 := by
  obtain ⟨_,_,R,hr,he⟩ := M.defect.2.2 ⟨p,hp⟩
  change (R:PlaneEnd)=1-discPencil p*(M.Q:PlaneEnd) at hr
  let D : Matˣ := Units.map planeCoordinates.toAlgEquiv.toMonoidHom R
  have dr : (D:Mat)=1-coordinates p*SC.angleU θ := by
    change planeCoordinates (R:PlaneEnd)=_
    rw [hr,map_sub,map_one,map_mul,pencil_coordinates,M.value,rotation_coordinates]
  have rr : Ring.inverse (1-coordinates p*SC.angleU θ)=planeCoordinates (↑R⁻¹:PlaneEnd) := by
    rw [←dr,Ring.inverse_unit];rfl
  have rp : Ring.inverse (1-discPencil p*realRotation (Real.cos θ) (Real.sin θ))=(↑R⁻¹:PlaneEnd) := by
    rw [←M.value,←hr,Ring.inverse_unit]
  rw [leftPolarValue,rp]
  change _=(⟪M.v,(↑R⁻¹:PlaneEnd) M.v⟫_ℂ-1)-(M.scalar p-1)/2
  rw [he]
  dsimp only [bidiscProduct]
  rw [rr,←pencil_coordinates,←rotation_coordinates,←M.value]
  change 2*expectation (planeState M.v) ((planeCoordinates (↑R⁻¹:PlaneEnd)*planeCoordinates (discPencil p))*
    (planeCoordinates (M.F p)*(planeCoordinates (M.Q:PlaneEnd)*planeCoordinates (↑R⁻¹:PlaneEnd))))=_
  rw [←map_mul,←map_mul,←map_mul,←map_mul,coordinates_expectation]
  simp only [mul_assoc]

end BidiscBohr.SupportLayers
#print axioms BidiscBohr.SupportLayers.signed_matrix_difference
#print axioms BidiscBohr.SupportLayers.signed_matrix_base
#print axioms BidiscBohr.SupportLayers.signed_matrix_bloch
