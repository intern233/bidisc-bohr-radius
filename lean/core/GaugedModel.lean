import GaugeCovariance
noncomputable section
namespace Bidisc.Agler
open ContinuousLinearMap Optim.BohrRadius
open scoped InnerProductSpace ComplexOrder

theorem diagonal_bounds (a b : ℂˣ) (ha : ‖(a:ℂ)‖=1) (hb : ‖(b:ℂ)‖=1) :
    ‖(diagonalUnit a b:PlaneEnd)‖≤1 ∧ ‖(↑(diagonalUnit a b)⁻¹:PlaneEnd)‖≤1 := by
  constructor
  · exact (pencil_norm _ _).trans (max_le ha.le hb.le)
  · exact (pencil_norm _ _).trans (max_le (by simp [ha]) (by simp [hb]))

theorem unit_inner (K : PlaneEndˣ) (hk : star (K:PlaneEnd)=(↑K⁻¹:PlaneEnd)) (x y : Plane) :
    ⟪(K:PlaneEnd) x,(K:PlaneEnd) y⟫_ℂ=⟪x,y⟫_ℂ := by
  change (K:PlaneEnd).adjoint=(↑K⁻¹:PlaneEnd) at hk
  rw [← adjoint_inner_right,hk,← mul_apply_eq_comp,Units.inv_mul,one_apply_eq_self]

theorem transformed_left_model {H : ℂ × ℂ → ℂ} {v : Plane} {W : ℂ × ℂ → PlaneEnd}
    (h : LeftPlaneModel H v W) (a b k : ℂˣ)
    (ha : ‖(a:ℂ)‖=1) (hb : ‖(b:ℂ)‖=1) (hk : ‖(k:ℂ)‖=1) :
    let K := diagonalUnit 1 k
    LeftPlaneModel (fun p => H (rotateInput a b p)) ((↑K⁻¹:PlaneEnd) v) (transformedW a b k W) := by
  let K := diagonalUnit 1 k
  let Φ := diagonalUnit a b
  let L := K*Φ
  obtain ⟨nK,niK⟩ := diagonal_bounds 1 k (by simp) hk
  obtain ⟨_,niΦ⟩ := diagonal_bounds a b ha hb
  have niL : ‖(↑L⁻¹:PlaneEnd)‖≤1 := by
    change ‖(↑Φ⁻¹:PlaneEnd)*(↑K⁻¹:PlaneEnd)‖≤1
    exact (norm_mul_le _ _).trans (mul_le_one₀ niΦ (norm_nonneg _) niK)
  dsimp only
  intro p
  let q := rotateInput a b p.val
  obtain ⟨nz,nw⟩ := rotateInput_norms a b ha hb p.val
  let qd : DiscData := ⟨q,nz.trans_lt p.property.1,nw.trans_lt p.property.2⟩
  obtain ⟨hol,hn,V,hV,coef⟩ := h qd
  have hol' := hol.comp (f:=rotateInput a b) (rotateInput_analytic a b p.val)
  refine ⟨(analyticAt_const.mul hol').mul analyticAt_const,?_,K⁻¹*V*K,?_,?_⟩
  · change ‖(↑L⁻¹:PlaneEnd)* W q*(K:PlaneEnd)‖ ≤ 1
    exact (norm_mul_le _ _).trans (mul_le_one₀ ((norm_mul_le _ _).trans
      (mul_le_one₀ niL (norm_nonneg _) hn)) (norm_nonneg _) nK)
  · change (↑K⁻¹:PlaneEnd)*(V:PlaneEnd)*(K:PlaneEnd)=1-discPencil p.val*((↑L⁻¹:PlaneEnd)*W q*(K:PlaneEnd))
    have z := rotated_pencil a b k p.val
    change discPencil q*(L:PlaneEnd)=(K:PlaneEnd)*discPencil p.val at z
    have z' : (↑K⁻¹:PlaneEnd)*discPencil q=discPencil p.val*(↑L⁻¹:PlaneEnd) := by
      have e := congrArg (fun A : PlaneEnd => (↑K⁻¹:PlaneEnd)*A*(↑L⁻¹:PlaneEnd)) z
      simpa [mul_assoc] using e
    change (V:PlaneEnd)=1-discPencil q*W q at hV
    rw [hV]
    simp only [mul_sub,sub_mul,mul_one,Units.inv_mul,← mul_assoc]
    rw [z']
  · change H q+1=2*⟪(↑K⁻¹:PlaneEnd) v,(↑(K⁻¹*V*K)⁻¹:PlaneEnd) ((↑K⁻¹:PlaneEnd) v)⟫_ℂ
    rw [coef]
    have invstar : star (↑K⁻¹:PlaneEnd)=(K:PlaneEnd) := by
      rw [← show star (K:PlaneEnd)=(↑K⁻¹:PlaneEnd) from diagonal_star 1 k (by simp) hk,star_star]
    have cancel : (↑(K⁻¹*V*K)⁻¹:PlaneEnd)* (↑K⁻¹:PlaneEnd)=(↑K⁻¹:PlaneEnd)*(↑V⁻¹:PlaneEnd) := by simp [mul_assoc]
    rw [← mul_apply_eq_comp,cancel]
    change _=2*⟪(↑K⁻¹:PlaneEnd) v,(↑K⁻¹:PlaneEnd) ((↑V⁻¹:PlaneEnd) v)⟫_ℂ
    rw [unit_inner K⁻¹ invstar]

theorem transformed_leftpolar (a b k : ℂˣ) (Q : PlaneEndˣ) (P : PlaneEnd)
    (W : ℂ × ℂ → PlaneEnd) (hp : W 0=P*(Q:PlaneEnd)) :
    let K := diagonalUnit 1 k
    let L := K*diagonalUnit a b
    transformedW a b k W 0=changeOperator L P*(transformedQ a b k Q:PlaneEnd) := by
  let K := diagonalUnit 1 k
  let L := K*diagonalUnit a b
  have z : rotateInput a b 0=0 := by apply Prod.ext <;> change _*0=0 <;> rw [mul_zero]
  change (↑L⁻¹:PlaneEnd)*W (rotateInput a b 0)*(K:PlaneEnd) =
    ((↑L⁻¹:PlaneEnd)*P*(L:PlaneEnd))*((↑L⁻¹:PlaneEnd)*(Q:PlaneEnd)*(K:PlaneEnd))
  rw [z,hp];simp [mul_assoc]

end Bidisc.Agler
#print axioms Bidisc.Agler.transformed_left_model
#print axioms Bidisc.Agler.transformed_leftpolar
