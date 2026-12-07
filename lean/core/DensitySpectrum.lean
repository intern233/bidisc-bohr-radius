import StatePhaseGeometry
import SCOuterFrame
open Matrix Finset WithLp Bohr135.Polar
open scoped Matrix.Norms.L2Operator ComplexConjugate InnerProductSpace
namespace BidiscBohr.SupportLayers
noncomputable section

def pureDensity (v : State) : Mat := vecMulVec (ofLp v) (star (ofLp v))

theorem density_hermitian (v : State) : (pureDensity v).IsHermitian := by
  ext i j
  simp [pureDensity,vecMulVec_apply, Matrix.conjTranspose_apply,mul_comm]

theorem expectation_trace (v : State) (X : Mat) :
    expectation v X = (X*pureDensity v).trace := by
  change inner ℂ v (toEuclideanCLM (n:=Fin 2) (𝕜:=ℂ) X v) = _
  rw [EuclideanSpace.inner_eq_star_dotProduct,ofLp_toEuclideanCLM,pureDensity,
    mul_vecMulVec,trace_vecMulVec]

theorem spectral_density {D : Mat} (h : D.IsHermitian) :
    D = ∑ i, (h.eigenvalues i:ℂ) • pureDensity (h.eigenvectorBasis i) := by
  ext j k
  conv_lhs => rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply]
  simp only [Matrix.mul_apply,Matrix.diagonal_apply,
    Matrix.star_apply,h.eigenvectorUnitary_apply,
    Function.comp_apply, Matrix.sum_apply, Matrix.smul_apply,smul_eq_mul,
    pureDensity,vecMulVec_apply,Pi.star_apply,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
  apply sum_congr rfl
  intro i _
  change ((h.eigenvectorBasis i) j * (h.eigenvalues i:ℂ)) * _ =
    (h.eigenvalues i:ℂ)*((h.eigenvectorBasis i) j * _)
  ring

theorem density_matrix_form (v : State) (hv : ‖v‖=1) :
    let τ := tau (v 0) (v 1)
    let C := cross (v 0) (v 1)
    pureDensity v = !![(((1+τ)/2:ℝ):ℂ),conj C/2;C/2,(((1-τ)/2:ℝ):ℂ)] := by
  have hn := PiLp.norm_sq_eq_of_L2 _ v
  rw [hv,one_pow,Fin.sum_univ_two] at hn
  ext i j
  fin_cases i <;> fin_cases j
  · change v 0*conj (v 0)=(((1+tau (v 0) (v 1))/2:ℝ):ℂ)
    rw [Complex.mul_conj,←Complex.sq_norm]
    congr 1; unfold tau; linarith
  · change v 0*conj (v 1)=conj (cross (v 0) (v 1))/2
    simp [cross,show conj (2:ℂ)=2 from map_ofNat _ 2]; ring
  · change v 1*conj (v 0)=cross (v 0) (v 1)/2
    rw [cross]; ring
  · change v 1*conj (v 1)=(((1-tau (v 0) (v 1))/2:ℝ):ℂ)
    rw [Complex.mul_conj,←Complex.sq_norm]
    congr 1; unfold tau; linarith

theorem central_density : pureDensity SC.referenceState = !![(1/2:ℂ),Complex.I/2; -Complex.I/2,1/2] := by
  have hn : ((SC.refScale:ℝ):ℂ)^2=1/2 := by rw [←Complex.ofReal_pow,SC.refScale_sq]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pureDensity,SC.referenceState,Complex.conj_ofReal,Complex.conj_I] <;>
    ring_nf <;> simp [Complex.I_sq,hn] <;> ring

def stateDelta (v : State) := pureDensity v-pureDensity SC.referenceState
theorem stateHermitian (v : State) : (stateDelta v).IsHermitian :=
  (density_hermitian v).sub (density_hermitian _)
def traceNormDelta (v : State) := ∑ i, |(stateHermitian v).eigenvalues i|

theorem traceNormDelta_sq (v : State) (hv : ‖v‖=1) :
    (traceNormDelta v)^2 =
      (tau (v 0) (v 1))^2+(cross (v 0) (v 1)).re^2+((cross (v 0) (v 1)).im+1)^2 := by
  let τ := tau (v 0) (v 1)
  let C := cross (v 0) (v 1)
  have hm : stateDelta v = !![((τ:ℝ):ℂ)/2,(conj C-Complex.I)/2;
      (C+Complex.I)/2,-((τ:ℝ):ℂ)/2] := by
    rw [stateDelta,density_matrix_form v hv,central_density]
    ext i j; fin_cases i <;> fin_cases j <;> simp [τ,C] <;> ring
  have htr : (stateDelta v).trace = 0 := by rw [hm,trace_fin_two]; simp; ring
  let e := (stateHermitian v).eigenvalues
  have he : e 0+e 1=0 := by
    have h := congrArg Complex.re (stateHermitian v).trace_eq_sum_eigenvalues
    simpa [e,htr,Fin.sum_univ_two,eq_comm] using h
  have hdet : e 0*e 1 = -(τ^2+C.re^2+(C.im+1)^2)/4 := by
    have h := congrArg Complex.re (stateHermitian v).det_eq_prod_eigenvalues
    conv_lhs at h => rw [hm,Matrix.det_fin_two]
    rw [Fin.prod_univ_two] at h
    change _ = ((e 0:ℂ)*(e 1:ℂ)).re at h
    simp [Complex.mul_re,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.conj_re,
      Complex.conj_im] at h
    linarith only [h]
  change (∑ i, |e i|)^2 = _
  rw [Fin.sum_univ_two,show e 1= - e 0 by linarith,abs_neg,← two_mul,mul_pow,sq_abs]
  change _ = τ^2+C.re^2+(C.im+1)^2
  nlinarith only [hdet, congrArg (fun y => e 0*y) he]

theorem traceNormDelta_bloch (c s : ℝ) (hcs : c^2+s^2=1) (v : State) (hv : ‖v‖=1)
    (hY : (cross (v 0) (v 1)).im ≤ 0) :
    let U := u c s (v 0) (v 1)
    let Q := q c s (v 0) (v 1)
    traceNormDelta v = Real.sqrt (U^2+Q^2+(1-Real.sqrt (1-U^2-Q^2))^2) := by
  let a := v 0
  let b := v 1
  have hn : ‖a‖^2+‖b‖^2=1 := by simpa [a,b,Fin.sum_univ_two,hv] using (PiLp.norm_sq_eq_of_L2 _ v).symm
  have hb := bloch_identity c s hcs a b hn
  have hrot : (u c s a b)^2+(q c s a b)^2=(tau a b)^2+(cross a b).re^2 := by
    unfold u q
    linear_combination ((tau a b)^2 + (cross a b).re^2)*hcs
  have hy : Real.sqrt (1-(u c s a b)^2-(q c s a b)^2) = -(cross a b).im := by
    rw [show 1-(u c s a b)^2-(q c s a b)^2 = (cross a b).im^2 by linarith,Real.sqrt_sq_eq_abs,
      abs_of_nonpos hY]
  change _ = Real.sqrt ((u c s a b)^2+(q c s a b)^2+(1-Real.sqrt (1-(u c s a b)^2-(q c s a b)^2))^2)
  rw [hy,hrot]
  have ht : 0 ≤ traceNormDelta v := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [← Real.sqrt_sq ht]
  congr 1
  rw [traceNormDelta_sq _ hv]
  dsimp only [a,b]; ring

#print axioms spectral_density
#print axioms traceNormDelta_bloch
end
end BidiscBohr.SupportLayers
