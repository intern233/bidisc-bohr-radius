import GaugedModel
noncomputable section
namespace Bidisc.Agler
open ContinuousLinearMap Optim.BohrRadius
open scoped InnerProductSpace ComplexOrder

private theorem norm_mul_one {A B : PlaneEnd} (ha : ‖A‖≤1) (hb : ‖B‖≤1) : ‖A*B‖≤1 :=
  (norm_mul_le A B).trans (mul_le_one₀ ha (norm_nonneg _) hb)

theorem changeOperator_positive (L : PlaneEndˣ) (hs : star (L:PlaneEnd)=(↑L⁻¹:PlaneEnd))
    (P : PlaneEnd) (hp : P.IsPositive) : (changeOperator L P).IsPositive := by
  apply (changeOperator L P).nonneg_iff_isPositive.mp
  change 0≤(↑L⁻¹:PlaneEnd)*P*(L:PlaneEnd)
  rw [← hs]
  exact star_left_conjugate_nonneg (P.nonneg_iff_isPositive.mpr hp) _

/-- A single simultaneous, domain-wide gauge for an original UZ Herglotz
model and its prescribed constant polar factor. The output has the paper's
ZQ order, the actual first-quadrant rotation, and exactly the conjugate of
the original perturbation F under one constant unitary change of basis. -/
theorem normalized_gauge {H : ℂ × ℂ → ℂ} {v : Plane} {W : ℂ × ℂ → PlaneEnd}
    (model : PlaneModel H v W) (U : Plane ≃ₗᵢ[ℂ] Plane) (P : PlaneEnd)
    (hp : P.IsPositive) (polar : W 0=U.toContinuousLinearEquiv.toContinuousLinearMap*P) :
    ∃ (θ : ℝ) (a b k : ℂˣ), 0≤θ ∧ θ≤Real.pi/2 ∧ ‖(a:ℂ)‖=1 ∧ ‖(b:ℂ)‖=1 ∧ ‖(k:ℂ)‖=1 ∧
      let K := diagonalUnit 1 k
      let L := K*diagonalUnit a b
      let Q := transposeUnit (operatorUnit U)
      let Q' := transformedQ a b k Q
      let Wt := fun p => planeTranspose (W p)
      let W' := transformedW a b k Wt
      let P' := changeOperator L (planeTranspose P)
      let v' := (↑K⁻¹:PlaneEnd) (conjugatePlane v)
      let H' := fun p => H (rotateInput a b p)
      (Q':PlaneEnd)=realRotation (Real.cos θ) (Real.sin θ) ∧ P'.IsPositive ∧
      LeftPlaneModel H' v' W' ∧ W' 0=P'*(Q':PlaneEnd) ∧
      PolarComparison H' v' Q' P' (LinearMap.trace ℂ Plane (1-P).toLinearMap).re
        (fun p => changeOperator L (comparisonF Q Wt (rotateInput a b p))) := by
  obtain ⟨θ,a,b,k,hθ,hθ',ha,hb,hk,eq⟩ := left_unitary_gauge U
  refine ⟨θ,a,b,k,hθ,hθ',ha,hb,hk,?_⟩
  let K := diagonalUnit 1 k
  let Φ := diagonalUnit a b
  let L := K*Φ
  let Q := transposeUnit (operatorUnit U)
  let Q' := transformedQ a b k Q
  let Wt := fun p => planeTranspose (W p)
  let W' := transformedW a b k Wt
  let P' := changeOperator L (planeTranspose P)
  obtain ⟨hleft,hpos,htrace,hQ,hQi,_⟩ := transpose_polar (W 0) P U polar hp
  have hsg : star (L:PlaneEnd)=(↑L⁻¹:PlaneEnd) := by
    change star ((K:PlaneEnd)*(Φ:PlaneEnd))=(↑Φ⁻¹:PlaneEnd)*(↑K⁻¹:PlaneEnd)
    rw [star_mul,show star (K:PlaneEnd)=(↑K⁻¹:PlaneEnd) from diagonal_star 1 k (by simp) hk,
      show star (Φ:PlaneEnd)=(↑Φ⁻¹:PlaneEnd) from diagonal_star a b ha hb]
  have hl := transformed_left_model (transpose_plane_model model) a b k ha hb hk
  have hleft' := transformed_leftpolar a b k Q (planeTranspose P) Wt hleft
  have positive := changeOperator_positive L hsg (planeTranspose P) hpos
  obtain ⟨kn,ki⟩ := diagonal_bounds 1 k (by simp) hk
  obtain ⟨fn,fi⟩ := diagonal_bounds a b ha hb
  have nQ' : ‖(Q':PlaneEnd)‖≤1 := by
    change ‖((↑Φ⁻¹:PlaneEnd)*(↑K⁻¹:PlaneEnd))*(Q:PlaneEnd)*(K:PlaneEnd)‖≤1
    exact norm_mul_one (norm_mul_one (norm_mul_one fi ki) hQ) kn
  have niQ' : ‖(↑Q'⁻¹:PlaneEnd)‖≤1 := by
    change ‖(↑((K*Φ)⁻¹*Q*K)⁻¹:PlaneEnd)‖≤1
    simp only [mul_inv_rev,inv_inv,Units.val_mul]
    exact norm_mul_one ki (norm_mul_one hQi (norm_mul_one kn fn))
  have ready := polar_comparison_of_left hl Q' P' hleft' nQ' niQ'
  have trace : LinearMap.trace ℂ Plane (1-P').toLinearMap=LinearMap.trace ℂ Plane (1-planeTranspose P).toLinearMap := by
    change LinearMap.trace ℂ Plane (1-changeOperator L (planeTranspose P)).toLinearMap=_
    rw [← changeOperator_subone,changeOperator_trace]
  have cov : comparisonF Q' W' = fun p => changeOperator L (comparisonF Q Wt (rotateInput a b p)) :=
    funext (transformed_F a b k Q Wt)
  dsimp only
  refine ⟨transformed_constant_rotation a b k Q _ eq,positive,hl,hleft',?_⟩
  change PolarComparison _ _ Q' P' _ _ at ready
  change PolarComparison _ _ Q' P' _ _
  rw [← htrace,← trace,← cov]
  exact ready

end Bidisc.Agler
#print axioms Bidisc.Agler.normalized_gauge
