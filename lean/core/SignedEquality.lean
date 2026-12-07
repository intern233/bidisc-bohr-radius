import SignedMatrixModel
import ExactReducing
import PolarModelGap
noncomputable section
namespace BidiscBohr.SupportLayers
open Bidisc.Agler Bohr135.Polar Optim.BohrRadius ContinuousLinearMap
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder
variable {H : ℂ × ℂ → ℂ} {coeff weight : ℕ → ℕ → ℂ} {θ t : ℝ}

private theorem rotation_isometry (c s : ℝ) (hcs : c^2+s^2=1) (x : Plane) :
    ‖realRotation c s x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  change ‖(c:ℂ)*x.fst+(-(s:ℂ))*x.snd‖^2+‖(s:ℂ)*x.fst+(c:ℂ)*x.snd‖^2 = ‖x.fst‖^2+‖x.snd‖^2
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im]
  linear_combination (x.fst.re^2+x.fst.im^2+x.snd.re^2+x.snd.im^2)*hcs

/-- Zero trace really eliminates the full infinite-dimensional feedback;
the transfer is the constant unitary, and H equals its two-state polar. -/
theorem signed_exact_polar (M : SignedModel H coeff weight θ t) (hz : t=0) :
    M.P=1 ∧ ∀ p : DiscData, M.W p.val=(M.Q:PlaneEnd) ∧
      M.scalar p.val=1+2*leftPolarValue (Real.cos θ) (Real.sin θ) M.v p.val := by
  have h := signed_matrix_base M
  have ht : (matrixDefect M (0,0)).trace=0 := by
    apply Complex.ext
    · have e := h.2.trans hz;change _=0;linarith only [e]
    · exact (RCLike.nonneg_iff.mp h.1.trace_nonneg).2
  have hf : M.F 0=0 := planeCoordinates.injective (by
    rw [map_zero];exact h.1.trace_eq_zero_iff.mp ht)
  have hp := congrArg (fun A : PlaneEnd => (2:ℝ) • A) (M.defect.1.symm.trans hf)
  simp only [smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul] at hp
  change 1-M.P=(2:ℝ) • (0:PlaneEnd) at hp
  have z : (2:ℝ) • (0:PlaneEnd)=0 := by ext x; simp
  rw [z,sub_eq_zero] at hp
  have base : M.W 0=(M.Q:PlaneEnd) := by rw [M.base,←hp,one_mul]
  have iso (x : Plane) : ‖M.W 0 x‖=‖x‖ := by rw [base,M.value];exact rotation_isometry _ _ (Real.cos_sq_add_sin_sq θ) x
  refine ⟨hp.symm,fun p => ?_⟩
  have hc := (transfer_constant_of_isometry M.W (fun q => ⟨(M.transfer q).1,(M.transfer q).2.1⟩) iso p).trans base
  refine ⟨hc,?_⟩
  obtain ⟨_,_,R,hR,e⟩ := M.transfer p
  change (R:PlaneEnd)=1-discPencil p.val*M.W p.val at hR
  rw [hc,M.value] at hR
  rw [leftPolarValue,←hR,Ring.inverse_unit]
  linear_combination e

theorem left_polar_of_center (θ : ℝ) (v : Plane) (hn : ‖v‖=1) (hy : stateY v≤0)
    (hu : leftU (Real.cos θ) (Real.sin θ) v=0) (hq : leftQ (Real.cos θ) (Real.sin θ) v=0)
    (p : DiscData) : leftPolarValue (Real.cos θ) (Real.sin θ) v p.val=Original.hTheta θ p.val := by
  let g := leftRightState v
  let c := Real.cos θ
  let s := Real.sin θ
  have gm : ‖g.fst‖^2+‖g.snd‖^2=1 := by rw [(leftRight_norms _).1,(leftRight_norms _).2,← WithLp.prod_norm_sq_eq_of_L2,hn];norm_num
  have gy : (cross g.fst g.snd).im≤0 := by
    rw [leftRight_cross,Complex.neg_im,Complex.conj_im,neg_neg];exact hy
  change u c s g.fst g.snd=0 at hu
  change q c s g.fst g.snd=0 at hq
  have h := bloch_identity c s (Real.cos_sq_add_sin_sq θ) g.fst g.snd gm
  rw [hu,hq] at h
  have e : (cross g.fst g.snd).im= -1 := by nlinarith only [h,gy]
  obtain ⟨az,aw,iz,iw⟩ := numerator_coordinates c s g.fst g.snd gm
  have eqz : numZ c s g.fst g.snd=Original.phase θ/2 := by
    apply Complex.ext
    · rw [az,hu,add_zero,Original.phase,Complex.div_ofNat_re,Complex.add_re,Complex.mul_I_re,Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero]
    · rw [iz,e,Original.phase,Complex.div_ofNat_im,Complex.add_im,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,zero_add];ring
  have eqw : numW c s g.fst g.snd=Original.phase θ/2 := by
    apply Complex.ext
    · rw [aw,hu,sub_zero,Original.phase,Complex.div_ofNat_re,Complex.add_re,Complex.mul_I_re,Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero]
    · rw [iw,e,Original.phase,Complex.div_ofNat_im,Complex.add_im,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,zero_add];ring
  rw [left_polar_rational _ _ (Real.cos_sq_add_sin_sq θ) v hn p]
  change ratNum 0 (numZ c s g.fst g.snd) (numW c s g.fst g.snd) (-1) p.val.1 p.val.2 / _=_
  rw [eqz,eqw]
  unfold Original.hTheta ratNum ratDen
  congr 1 <;> ring

/-- Equality within the centered angular envelope fixes both Bloch
coordinates; positivity of the second-order gap is explicit. -/
theorem exact_model_center (θ u q r : ℝ) (hR : r≤(Support.R:ℝ)) (hr : 0<r)
    (hs : 0<Real.sin θ) (hc : Real.cos θ≠0) (hd : u^2+q^2≤1)
    (he : (∑' d,weightedMass (polarModelCoeff (Real.cos θ) (Real.sin θ) 0 0) r d) ≤
      ∑' d,weightedMass (polarModelCoeff (Real.cos θ) (Real.sin θ) u q) r d) : u=0 ∧ q=0 := by
  have h := (polar_mass_gap θ u q r hr.le hR hs.le hd).2
  have z : (r^2*(Real.sin θ)*(Real.cos θ)^2/2)*(u^2+q^2) ≤ 0 := by linarith only [he,h]
  have pos : 0<r^2*(Real.sin θ)*(Real.cos θ)^2/2 := by positivity
  have k := nonpos_of_mul_nonpos_right z pos
  exact ⟨by nlinarith only [k,sq_nonneg u,sq_nonneg q],by nlinarith only [k,sq_nonneg u,sq_nonneg q]⟩

end BidiscBohr.SupportLayers
#print axioms BidiscBohr.SupportLayers.signed_exact_polar
#print axioms BidiscBohr.SupportLayers.left_polar_of_center
#print axioms BidiscBohr.SupportLayers.exact_model_center
