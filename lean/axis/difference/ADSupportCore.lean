import ReferenceSupport
import OuterTransfer
open Matrix Finset MeasureTheory Optim.BohrRadius
open scoped ComplexOrder ComplexConjugate BigOperators
namespace BidiscBohr.AngleDifference
open Support SupportLayers SC
noncomputable section

theorem frob_le_trace {P : M₂} (hp : P.PosSemidef) : frob P ≤ P.trace.re := by
  have h (i j : Fin 2) : conj (P j i)=P i j := congrFun (congrFun hp.isHermitian i) j
  have a : (P 0 0).im=0 := by have u := congrArg Complex.im (h 0 0); simp only [Complex.conj_im] at u; linarith
  have b : (P 1 1).im=0 := by have u := congrArg Complex.im (h 1 1); simp only [Complex.conj_im] at u; linarith
  have t := (Complex.nonneg_iff.mp hp.trace_nonneg).1
  have det := (Complex.nonneg_iff.mp hp.det_nonneg).1
  have hd := h 1 0
  rw [Matrix.det_fin_two,← hd] at det
  simp only [Complex.sub_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,a,b] at det
  apply (sq_le_sq₀ (frob_nonneg _) t).mp
  rw [frob_sq,Matrix.trace_fin_two]
  simp only [Fin.sum_univ_two,←hd,Complex.norm_conj,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.conj_re,Complex.conj_im,a,b]
  nlinarith only [det]

theorem complexPair_norm_le (D P : M₂) : ‖complexPair D P‖ ≤ frob D*frob P := by
  let v := fun (p : Fin 2 × Fin 2) => ‖D p.1 p.2‖
  let w := fun (p : Fin 2 × Fin 2) => ‖P p.1 p.2‖
  have n (A : M₂) : (∑ p : Fin 2 × Fin 2, ‖A p.1 p.2‖^2)=frob A^2 := by
    simp only [Fintype.sum_prod_type,frob_sq]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
  have hab : ‖complexPair D P‖ ≤ ∑ p : Fin 2 × Fin 2, v p*w p := by
    unfold complexPair
    simpa only [v,w,norm_mul,Fintype.sum_prod_type] using norm_sum_le Finset.univ (fun p : Fin 2 × Fin 2 => D p.1 p.2*P p.1 p.2)
  apply hab.trans
  apply (sq_le_sq₀ (Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (frob_nonneg _) (frob_nonneg _))).mp
  simpa only [v,w,n,mul_pow] using cs

private theorem pair_sub (D E P : M₂) : complexPair (D-E) P=complexPair D P-complexPair E P := by
  simp only [complexPair,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]
private theorem pair_scale (z : ℂ) (D P : M₂) : complexPair (z • D) P=z*complexPair D P := by
  simp only [complexPair,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem mode_pair_lipschitz (p : Ind) (E E' : M₂) (P : Torus 1 → M₂) (x : Torus 1)
    (hp : (P x).PosSemidef) :
    |modePair p E P x-modePair p E' P x| ≤ (mult p.1 p.2:ℝ)*frob (E-E')*(P x).trace.re := by
  let z := (mult p.1 p.2:ℂ)*character (-(p.1:ℤ)) (-(p.2:ℤ)) x
  have eq (A : M₂) : modePair p A P x = (z*complexPair A (P x)).re := by
    change pairing (Support.herm (z • A)) (P x)=_
    rw [herm_pairing (z • A) _ hp.isHermitian,pair_scale]
  rw [eq,eq,←Complex.sub_re,←mul_sub,←pair_sub]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,show ‖z‖=(mult p.1 p.2:ℝ) by simp [z,norm_mul,char_norm]]
  have h := (complexPair_norm_le (E-E') (P x)).trans
    (mul_le_mul_of_nonneg_left (frob_le_trace hp) (frob_nonneg _))
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) _)

variable {F : ℂ × ℂ → M₂} {a : Fin 2 → Fin 2 → ℕ → ℕ → ℂ}
variable (hF : ∀ i j, AnalyticOn ℂ (fun p => F p i j) unitBidisc)
variable (ha : ∀ i j, HasBidiscCoefficients (fun p => F p i j) (a i j))
variable (hc : (F (0,0)).IsHermitian)
variable (hp : ∀ p∈unitBidisc, (F p+(F p).conjTranspose).PosSemidef)

include hF ha hc hp in
theorem moment_lipschitz (p : Ind) (E E' : M₂) {σ : ℝ} (h0 : 0≤σ) (h1 : σ<1) :
    |momentValue a σ p E-momentValue a σ p E'| ≤
      (mult p.1 p.2:ℝ)*frob (E-E')*(2*(F (0,0)).trace.re) := by
  let P := density (T:=1) F σ
  have h₁ := mode_integral hF ha hc h0 h1 p E
  have h₂ := mode_integral hF ha hc h0 h1 p E'
  have ct (f : Torus 1 → ℝ) (h : Continuous f) := h.integrable_of_hasCompactSupport (μ:=probability 1) (HasCompactSupport.of_compactSpace f)
  have gt : Continuous (fun x : Torus 1 => (P x).trace.re) := by
    change Continuous (fun x : Torus 1 => (∑ i : Fin 2, P x i i).re)
    have hi (i : Fin 2) : Continuous (fun x : Torus 1 => P x i i) := density_continuous hF ha h0 h1 i i
    fun_prop
  rw [← h₁.2,←h₂.2,←integral_sub (ct _ h₁.1) (ct _ h₂.1),←density_trace hF ha hc h0 h1]
  let f := fun x => modePair p E P x-modePair p E' P x
  change |∫ x, f x ∂probability 1| ≤ _
  apply (norm_integral_le_integral_norm f).trans
  rw [←integral_const_mul]
  apply integral_mono (ct _ (h₁.1.sub h₂.1).norm) (ct _ (continuous_const.mul gt))
  intro x
  exact mode_pair_lipschitz _ _ _ _ _ (density_positive hp h0 h1 x)

#print axioms moment_lipschitz
end
end BidiscBohr.AngleDifference
