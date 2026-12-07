import UnitaryGauge

noncomputable section
namespace Bidisc.Agler
open ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

private theorem diagonal_phase_inner (γ : ℂ) (hγ : ‖γ‖=1) (a b : Plane) :
    ⟪pencil 1 γ a,pencil 1 γ b⟫_ℂ=⟪a,b⟫_ℂ := by
  have hk : γ*conj γ=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hγ]; norm_num
  rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  change (1*b.fst)*conj (1*a.fst) + (γ*b.snd)*conj (γ*a.snd)=
    b.fst*conj a.fst + b.snd*conj a.snd
  rw [map_mul,map_one,map_mul]; linear_combination b.snd*conj a.snd*hk

/-- Coordinate rotations of the analytic variables and a diagonal unitary
change of state preserve every scalar homogeneous moment in the UZ order. -/
theorem unitary_gauge_moments (U : Plane ≃ₗᵢ[ℂ] Plane) (h : Plane) :
    ∃ (θ : ℝ) (α β : ℂ) (g : Plane), 0≤θ ∧ θ≤Real.pi/2 ∧ ‖α‖=1 ∧ ‖β‖=1 ∧
      ‖g‖=‖h‖ ∧ ‖g.fst‖=‖h.fst‖ ∧ ‖g.snd‖=‖h.snd‖ ∧
      ∀ (z w : ℂ) (n : ℕ), ⟪h,(((U.toContinuousLinearEquiv.toContinuousLinearMap*pencil z w : Plane →L[ℂ] Plane)^n) : Plane →L[ℂ] Plane) h⟫_ℂ =
        ⟪g,(((realRotation (Real.cos θ) (Real.sin θ)*pencil (α*z) (β*w) : Plane →L[ℂ] Plane)^n) : Plane →L[ℂ] Plane) g⟫_ℂ := by
  obtain ⟨θ,α,β,γ,ht,ht',ha,hb,hγ,inter⟩ := unitary_gauge U
  let g := pencil 1 (conj γ) h
  have hk : γ*conj γ=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hγ]; norm_num
  have e : pencil 1 γ g = h := by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · change 1*(1*h.fst)=h.fst; ring
    · change γ*(conj γ*h.snd)=h.snd
      rw [← mul_assoc,hk,one_mul]
  have g1 : ‖g.fst‖=‖h.fst‖ := by change ‖(1:ℂ)*h.fst‖=_; simp
  have g2 : ‖g.snd‖=‖h.snd‖ := by change ‖conj γ*h.snd‖=_; simp [norm_mul,hγ]
  have gn : ‖g‖=‖h‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2,g1,g2]
  refine ⟨θ,α,β,g,ht,ht',ha,hb,gn,g1,g2,?_⟩
  intro z w n
  let A : Plane →L[ℂ] Plane := U.toContinuousLinearEquiv.toContinuousLinearMap*pencil z w
  let B : Plane →L[ℂ] Plane := realRotation (Real.cos θ) (Real.sin θ)*pencil (α*z) (β*w)
  have powers (n : ℕ) : (A^n) (pencil 1 γ g) = pencil 1 γ ((B^n) g) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      change A ((A^n) (pencil 1 γ g)) = pencil 1 γ (B ((B^n) g))
      rw [ih]
      exact inter z w ((B^n) g)
  change ⟪h,(A^n) h⟫_ℂ=⟪g,(B^n) g⟫_ℂ
  rw [← e,powers,diagonal_phase_inner γ hγ]

end Bidisc.Agler
#print axioms Bidisc.Agler.unitary_gauge_moments
