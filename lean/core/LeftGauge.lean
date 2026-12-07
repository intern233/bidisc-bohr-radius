import CircleSubstitution
noncomputable section
namespace Bidisc.Agler
open ContinuousLinearMap
open scoped InnerProductSpace

theorem diagonal_mul (a b c d : ℂˣ) : diagonalUnit a b*diagonalUnit c d=diagonalUnit (a*c) (b*d) := by
  apply Units.ext
  exact pencil_mul a b c d

theorem diagonal_inv (a b : ℂˣ) : (diagonalUnit a b)⁻¹=diagonalUnit a⁻¹ b⁻¹ := by apply Units.ext;rfl

theorem diagonal_units_commute (a b c d : ℂˣ) : diagonalUnit a b*diagonalUnit c d=diagonalUnit c d*diagonalUnit a b := by
  rw [diagonal_mul,diagonal_mul,mul_comm a c,mul_comm b d]

theorem transpose_matrix (a b c d : ℂ) : planeTranspose (planeMatrix a b c d) = planeMatrix a c b d := by
  unfold planeTranspose
  rw [planeBasis_zero,planeBasis_one,planeMatrix_apply,planeMatrix_apply]
  change planeMatrix (a*1+b*0) (c*1+d*0) (a*0+b*1) (c*0+d*1)=_
  simp

theorem transpose_rotation_sign (c s : ℝ) :
    planeTranspose (realRotation c s)*(diagonalUnit 1 (-1):PlaneEnd) =
      (diagonalUnit 1 (-1):PlaneEnd)*realRotation c s := by
  rw [realRotation,transpose_matrix]
  ext1 x
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · change (c:ℂ)*(1*x.fst)+(s:ℂ)*(-1*x.snd)=1*((c:ℂ)*x.fst+(-(s:ℂ))*x.snd)
    ring
  · change (-(s:ℂ))*(1*x.fst)+(c:ℂ)*(-1*x.snd)=(-1)*((s:ℂ)*x.fst+(c:ℂ)*x.snd)
    ring

/-- The same angle as in the original UZ right gauge. After transposition,
a diagonal sign produces the paper's real rotation (rather than its inverse).
The input phases are identical in both conventions. -/
theorem left_gauge_from_right (U : Plane ≃ₗᵢ[ℂ] Plane) (θ : ℝ) (α β γ : ℂ)
    (ha : ‖α‖=1) (hb : ‖β‖=1) (hc : ‖γ‖=1)
    (h : ∀ z w : ℂ, ∀ x : Plane, U (pencil z w (pencil 1 γ x)) =
       pencil 1 γ (realRotation (Real.cos θ) (Real.sin θ) (pencil (α*z) (β*w) x))) :
    let a := phaseUnit α ha
    let b := phaseUnit β hb
    let k := -(phaseUnit γ hc)⁻¹
    let K := diagonalUnit 1 k
    let Q := transposeUnit (operatorUnit U)
    ‖(k:ℂ)‖=1 ∧ (Q:PlaneEnd)*(K:PlaneEnd)=(K:PlaneEnd)*(diagonalUnit a b:PlaneEnd)*realRotation (Real.cos θ) (Real.sin θ) := by
  let a := phaseUnit α ha
  let b := phaseUnit β hb
  let d := phaseUnit γ hc
  let D := diagonalUnit 1 d
  let Φ := diagonalUnit a b
  let S := diagonalUnit 1 (-1)
  let Q := transposeUnit (operatorUnit U)
  let R := realRotation (Real.cos θ) (Real.sin θ)
  have hk : ‖((-(d⁻¹):ℂˣ):ℂ)‖=1 := by simp [d,phaseUnit,hc]
  have eq : (operatorUnit U:PlaneEnd)*(D:PlaneEnd)=(D:PlaneEnd)*R*(Φ:PlaneEnd) := by
    ext1 x
    have e := h 1 1 x
    rw [planePencil_id] at e
    change U (pencil 1 γ x)=pencil 1 γ (realRotation (Real.cos θ) (Real.sin θ) (pencil α β x))
    simpa only [one_apply_eq_self,mul_one] using e
  have trans := congrArg planeTranspose eq
  have diag (u v : ℂˣ) : planeTranspose (diagonalUnit u v:PlaneEnd)=(diagonalUnit u v:PlaneEnd) :=
    planeTranspose_pencil _ _
  rw [planeTranspose_mul,planeTranspose_mul,planeTranspose_mul,show planeTranspose (D:PlaneEnd)=(D:PlaneEnd) from diag 1 d,show planeTranspose (Φ:PlaneEnd)=(Φ:PlaneEnd) from diag a b] at trans
  change (D:PlaneEnd)*(Q:PlaneEnd)=(Φ:PlaneEnd)*(planeTranspose R*(D:PlaneEnd)) at trans
  have sign : planeTranspose R*(S:PlaneEnd)=(S:PlaneEnd)*R := transpose_rotation_sign _ _
  have comm : (Φ:PlaneEnd)*(S:PlaneEnd)=(S:PlaneEnd)*(Φ:PlaneEnd) :=
    congrArg (fun u : PlaneEndˣ => (u:PlaneEnd)) (diagonal_units_commute a b 1 (-1))
  have K_eq : diagonalUnit 1 (-(d⁻¹))=D⁻¹*S := by
    dsimp only [D,S]
    rw [diagonal_inv,diagonal_mul]; simp
  refine ⟨hk,?_⟩
  change (Q:PlaneEnd)*(diagonalUnit 1 (-(d⁻¹)):PlaneEnd)=(diagonalUnit 1 (-(d⁻¹)):PlaneEnd)*(Φ:PlaneEnd)*R
  rw [K_eq]
  simp only [Units.val_mul]
  calc
    _ = (↑D⁻¹:PlaneEnd)*((D:PlaneEnd)*(Q:PlaneEnd))*(↑D⁻¹:PlaneEnd)*(S:PlaneEnd) := by simp [← mul_assoc]
    _ = (↑D⁻¹:PlaneEnd)*(Φ:PlaneEnd)*(planeTranspose R*(S:PlaneEnd)) := by rw [trans];simp [mul_assoc]
    _ = _ := by rw [sign];simp only [← mul_assoc];rw [mul_assoc (↑D⁻¹:PlaneEnd) (Φ:PlaneEnd),comm,← mul_assoc]

theorem left_unitary_gauge (U : Plane ≃ₗᵢ[ℂ] Plane) :
    ∃ (θ : ℝ) (a b k : ℂˣ), 0≤θ ∧ θ≤Real.pi/2 ∧ ‖(a:ℂ)‖=1 ∧ ‖(b:ℂ)‖=1 ∧ ‖(k:ℂ)‖=1 ∧
    let K := diagonalUnit 1 k
    let Q := transposeUnit (operatorUnit U)
    (Q:PlaneEnd)*(K:PlaneEnd)=(K:PlaneEnd)*(diagonalUnit a b:PlaneEnd)*realRotation (Real.cos θ) (Real.sin θ) := by
  obtain ⟨θ,α,β,γ,t,t',ha,hb,hc,h⟩ := unitary_gauge U
  obtain ⟨hk,eq⟩ := left_gauge_from_right U θ α β γ ha hb hc h
  exact ⟨θ,phaseUnit α ha,phaseUnit β hb,-(phaseUnit γ hc)⁻¹,t,t',ha,hb,hk,eq⟩
end Bidisc.Agler
#print axioms Bidisc.Agler.left_unitary_gauge
