import CanonicalSign
noncomputable section
namespace Bidisc.Agler
open ContinuousLinearMap Optim.BohrRadius
open scoped InnerProductSpace ComplexConjugate ComplexOrder

/-- The original scalar germ, its support and the genuine joint polar model
are simultaneously oriented, with the imaginary Bloch coordinate nonpositive.
All transformed Taylor magnitudes and all real support products match the
original scalar germ entry by entry. -/
theorem joint_gauge_sign {H : ℂ × ℂ → ℂ} {c : ℕ → ℕ → ℂ}
    (hc : HasBidiscCoefficients H c) (weight : ℕ → ℕ → ℂ)
    {v : Plane} {W : ℂ × ℂ → PlaneEnd} (hv : ‖v‖=1) (model : PlaneModel H v W)
    (U : Plane ≃ₗᵢ[ℂ] Plane) (P : PlaneEnd) (hp : P.IsPositive)
    (polar : W 0=U.toContinuousLinearEquiv.toContinuousLinearMap*P) :
    ∃ (θ : ℝ) (a b : ℂˣ), 0≤θ ∧ θ≤Real.pi/2 ∧ ‖(a:ℂ)‖=1 ∧ ‖(b:ℂ)‖=1 ∧
      ∃ M : SignedModel (fun p => H (rotateInput a b p)) (rotateCoeff a b c)
        (rotateSupport a b weight) θ (LinearMap.trace ℂ Plane (1-P).toLinearMap).re,
      (∀ j k, ‖M.coeff j k‖=‖c j k‖) ∧ (∀ j k, ‖M.support j k‖=‖weight j k‖) ∧
      ∀ j k, (M.support j k*M.coeff j k).re=(weight j k*c j k).re := by
  obtain ⟨θ,a,b,k,ht,ht',ha,hb,hk,rot,pos,hm,hbase,hcomp⟩ := normalized_gauge model U P hp polar
  have nv : ‖(↑(diagonalUnit 1 k)⁻¹:PlaneEnd) (conjugatePlane v)‖=1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,WithLp.prod_norm_sq_eq_of_L2]
    change ‖(↑((1:ℂˣ)⁻¹):ℂ)*conj v.fst‖^2+‖(↑k⁻¹:ℂ)*conj v.snd‖^2=_
    simp only [inv_one,one_mul,Complex.norm_conj,norm_mul,Units.val_inv_eq_inv_val,Units.val_one,norm_one,norm_inv,hk,inv_one,one_mul]
    rw [← WithLp.prod_norm_sq_eq_of_L2,hv]
  obtain ⟨M⟩ := signed_model_of_gauge (rotate_coefficients hc a b ha hb) (rotateSupport a b weight)
    nv rot pos hm hbase hcomp
  exact ⟨θ,a,b,ht,ht',ha,hb,M,fun j k => (M.term_norm j k).trans (rotate_coeff_norm a b ha hb c j k),
    fun j k => (M.support_norm j k).trans (rotate_support_norm a b ha hb weight j k),
    fun j k => (M.weights j k).trans (congrArg Complex.re (rotate_support_product a b weight c j k))⟩

end Bidisc.Agler
#print axioms Bidisc.Agler.joint_gauge_sign
