import Ando
import AndoShift

/-! The commuting isometric dilation part of Andô's theorem, for arbitrary
complex Hilbert spaces, including simultaneous compression of all powers. -/
noncomputable section
namespace Bidisc.Proof
open Bidisc.AndoShift
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private def transposeBlock : Pair (Pair E) ≃ₗᵢ[ℂ] Pair (Pair E) where
  toFun x := WithLp.toLp 2 (WithLp.toLp 2 (x.fst.fst,x.snd.fst),
                            WithLp.toLp 2 (x.fst.snd,x.snd.snd))
  invFun x := WithLp.toLp 2 (WithLp.toLp 2 (x.fst.fst,x.snd.fst),
                             WithLp.toLp 2 (x.fst.snd,x.snd.snd))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [WithLp.prod_norm_sq_eq_of_L2]
    change ‖x.fst.fst‖^2 + ‖x.snd.fst‖^2 + (‖x.fst.snd‖^2 + ‖x.snd.snd‖^2) = _
    ring

/-- A commuting pair of contractions has an explicit commuting isometric
coextension. The embedding of the original Hilbert space is `x ↦ (x,0)`.
The last conclusion is the dilation identity for every pair of exponents. -/
theorem ando_commuting_isometric_dilation [CompleteSpace E]
    (S T : E →L[ℂ] E) (hs : ‖S‖ ≤ 1) (ht : ‖T‖ ≤ 1) (hst : Commute S T) :
    ∃ V₁ V₂ : State E (Pair E) →ₗᵢ[ℂ] State E (Pair E),
      (∀ x, V₁ (V₂ x) = V₂ (V₁ x)) ∧
      (∀ x, (V₁ x).fst = S x.fst) ∧ (∀ x, (V₂ x).fst = T x.fst) ∧
      (∀ (m n : ℕ) (x : E),
        ((V₁ : _ → _)^[m] ((V₂ : _ → _)^[n]
          (WithLp.toLp 2 (x, (0 : Tail (Pair E)))))).fst =
        (S : E → E)^[m] ((T : E → E)^[n] x)) := by
  obtain ⟨D₁, D₂, U, hsD, htD, hu⟩ := ando_defect_unitary S T hs ht hst
  let j := (WithLp.prodContinuousLinearEquiv 2 ℂ E E).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℂ E E)
  have jnorm (x : E) : ‖j x‖ = ‖x‖ := WithLp.norm_toLp_fst 2 E E x
  let R : Pair (Pair E) ≃ₗᵢ[ℂ] Pair (Pair E) := transposeBlock
  let e := (R.trans U).trans R
  have hcompat (x : E) :
      e (WithLp.toLp 2 ((j.comp D₁) (T x), (j.comp D₂) x)) =
        WithLp.toLp 2 ((j.comp D₂) (S x), (j.comp D₁) x) :=
    congrArg R (hu x)
  have energy {A D : E →L[ℂ] E} (h : ∀ x y, ⟪D x,D y⟫_ℂ = ⟪x,y⟫_ℂ - ⟪A x,A y⟫_ℂ)
      (x : E) : ‖A x‖ ^ 2 + ‖(j.comp D) x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hh := congrArg Complex.re (h x x)
    have law (v : E) : (⟪v,v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
    simp only [Complex.sub_re, law] at hh
    change ‖A x‖ ^ 2 + ‖j (D x)‖ ^ 2 = _
    rw [jnorm]
    linarith
  obtain ⟨V₁, V₂, hc, h₁, h₂⟩ := commuting_dilation_from_blocks S T (j.comp D₁) (j.comp D₂)
    (energy hsD) (energy htD) hst e hcompat
  refine ⟨V₁, V₂, hc, h₁, h₂, ?_⟩
  have power {A : E → E} {V : State E (Pair E) → State E (Pair E)}
      (h : ∀ w, (V w).fst = A w.fst) (n : ℕ) (y : State E (Pair E)) :
      (V^[n] y).fst = A^[n] y.fst := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, ih]
  intro m n x
  rw [power h₁, power h₂]
  rfl

end Bidisc.Proof
#print axioms Bidisc.Proof.ando_commuting_isometric_dilation
