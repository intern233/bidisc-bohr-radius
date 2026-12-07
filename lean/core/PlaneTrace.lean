import SingularFrames
import PolarBasis
import TraceLoss

noncomputable section
namespace Bohr135.Bootstrap
open scoped InnerProductSpace ComplexOrder
open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The actual active-plane contraction has a unitary factor and a positive
polar factor. The trace of its loss, including both singular directions, pays
for both the polar norm error and the comparison with the Gram residual. -/
theorem plane_trace_defect (T : E →L[ℂ] E) (hT : ‖T‖≤1)
    (hdim : Module.finrank ℂ E=2) (e : OrthonormalBasis (Fin 2) ℂ E)
    {p δ : ℝ} (hδ : δ<404/100000000) (hp : 414/1000≤p) (hq : p≤586/1000)
    (hres : 2*(7/2000)*(p*(1-‖T (e 0)‖^2)+(1-p)*(1-‖T (e 1)‖^2))≤δ) :
    ∃ (U : E ≃ₗᵢ[ℂ] E) (R : E →L[ℂ] E) (t : ℝ), R.IsPositive ∧
      T=U.toContinuousLinearEquiv.toContinuousLinearMap*R ∧
      t=(LinearMap.trace ℂ E (1-R).toLinearMap).re ∧ 0≤t ∧
      ‖T-U.toContinuousLinearEquiv.toContinuousLinearMap‖≤t ∧
      t ≤ δ/(2*(414/1000)*(7/2000)*(1+998/1000)) := by
  obtain ⟨b,hdiag⟩ := right_singular_basis T hdim
  let sig (i : Fin 2) := ‖T (b i)‖
  let t := (1-sig 0)+(1-sig 1)
  have bound (q : OrthonormalBasis (Fin 2) ℂ E) (i : Fin 2) : ‖T (q i)‖≤1 :=
    (T.le_opNorm (q i)).trans (by simpa only [q.norm_eq_one,mul_one] using hT)
  have pos (i : Fin 2) : 0≤sig i := norm_nonneg _
  have s_le (i : Fin 2) : sig i≤1 := bound b i
  have de (q : OrthonormalBasis (Fin 2) ℂ E) (i : Fin 2) : 0≤1-‖T (q i)‖^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (bound q i) 2
    linarith
  have htrace : (1-(sig 0)^2)+(1-(sig 1)^2) = (1-‖T (e 0)‖^2)+(1-‖T (e 1)‖^2) := by
    have ht := (gram_trace T b).symm.trans (gram_trace T e)
    dsimp only [sig]
    linarith
  obtain ⟨ha,hb,htδ⟩ := trace_loss_from_columns hδ hp hq (de e 0) (de e 1) hres
    (pos 0) (s_le 0) (pos 1) (s_le 1) htrace
  have spos (i : Fin 2) : 0<‖T (b i)‖ := by
    change 0<sig i
    have hi : i=0 ∨ i=1 := by omega
    rcases hi with rfl|rfl <;> linarith only [ha,hb]
  obtain ⟨c,hc⟩ := left_singular_basis T hdim b spos hdiag
  let U := b.equiv c (Equiv.refl (Fin 2))
  let R := U.symm.toContinuousLinearEquiv.toContinuousLinearMap*T
  have hU (i : Fin 2) : U (b i) = c i := by simp [U]
  have hR (i : Fin 2) : R (b i) = (sig i:ℂ) • b i := by
    change U.symm (T (b i)) = _
    rw [hc,map_smul,← hU i,U.symm_apply_apply]
  have hpos : R.IsPositive := by
    apply ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mpr
    let w (i : Fin 2) := ((Real.sqrt (sig i):ℝ):ℂ) • b i
    refine ⟨2,w,?_⟩
    suffices h : R.toLinearMap = (∑ m, InnerProductSpace.rankOne ℂ (w m) (w m)).toLinearMap from
      ContinuousLinearMap.ext fun x => DFunLike.congr_fun h x
    apply b.toBasis.ext
    intro i
    change R (b i) = (∑ m, InnerProductSpace.rankOne ℂ (w m) (w m)) (b i)
    rw [hR]
    simp only [ContinuousLinearMap.sum_apply,InnerProductSpace.rankOne_apply,w,inner_smul_left,
      Complex.conj_ofReal,orthonormal_iff_ite.mp b.orthonormal]
    fin_cases i <;> simp [Fin.sum_univ_two,smul_smul,← Complex.ofReal_mul,Real.mul_self_sqrt (pos _)]
  have hTR : T=U.toContinuousLinearEquiv.toContinuousLinearMap*R := by
    ext x
    change T x = U (U.symm (T x))
    simp
  have hsum : t=(LinearMap.trace ℂ E (1-R).toLinearMap).re := by
    rw [LinearMap.trace_eq_sum_inner _ b,Fin.sum_univ_two]
    simp [t,ContinuousLinearMap.sub_apply,hR,inner_sub_right,inner_smul_right,
      inner_self_eq_norm_sq_to_K,b.norm_eq_one,Complex.ofReal_re]
    simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_right,
      inner_self_eq_norm_sq_to_K,b.norm_eq_one,one_pow,Complex.ofReal_one,mul_one,Complex.ofReal_re]
    norm_num
  have ht : 0≤t := by dsimp [t]; linarith only [s_le 0,s_le 1]
  have small (i : Fin 2) : 1-t≤sig i := by
    dsimp only [t]
    have hi : i=0 ∨ i=1 := by omega
    rcases hi with rfl|rfl <;> linarith only [s_le 0,s_le 1]
  exact ⟨U,R,t,hpos,hTR,hsum,ht,canonical_polar_bound T b c sig hc ht small s_le,htδ⟩

#print axioms plane_trace_defect
end Bohr135.Bootstrap
