import SchurAgler
import StateResolvent
import ResolventOrder
import CayleyKernel
import CayleyNormalized

/-! Every normalized positive-real holomorphic function on the open bidisc has
one two-coordinate unitary resolvent model valid throughout the domain. -/
noncomputable section
namespace Bidisc.Agler
open Optim.BohrRadius Optim.BohrRadius.PositiveReal
open scoped InnerProductSpace ComplexConjugate

/-- A unit vector and a single unitary, with the doubled two-coordinate
orthogonal pencil, recover every value of H. -/
def ResolventModel (H : ℂ × ℂ → ℂ) (K L : Kernel DiscData)
    [Fact K.PosSemidef] [Fact L.PosSemidef] : Prop :=
  ∃ (U : DoubleState K L ≃ₗᵢ[ℂ] DoubleState K L) (v : DoubleState K L),
    ‖v‖=1 ∧ ∀ p : DiscData, ∃ D : (DoubleState K L →L[ℂ] DoubleState K L)ˣ,
      (D : DoubleState K L →L[ℂ] DoubleState K L) =
        1-U.toContinuousLinearEquiv.toContinuousLinearMap * fullPencil K L p.val.1 p.val.2 ∧
      H p + 1 = 2*⟪v,(↑D⁻¹ : DoubleState K L →L[ℂ] DoubleState K L) v⟫_ℂ

/-- Hilbert-space-valued Herglotz kernels on the actual open bidisc. -/
theorem normalized_positive_kernels {H : ℂ × ℂ → ℂ} (h : Normalized H) :
    ∃ K L : Kernel DiscData, K.PosSemidef ∧ L.PosSemidef ∧ ∀ i j : DiscData,
      star (H i) + H j = 2 * ((1 - star i.val.1 * j.val.1) * K i j 1 +
        (1 - star i.val.2 * j.val.2) * L i j 1) := by
  let z (p : DiscData) := p.val.1
  let w (p : DiscData) := p.val.2
  have hz (i : DiscData) : ‖z i‖ < 1 := i.property.1
  have hw (i : DiscData) : ‖w i‖ < 1 := i.property.2
  obtain ⟨A,B,hA,hB,hAB⟩ := Bidisc.FiniteAgler.global_schur (cayley_isSchur h) z w hz hw
  have hC (i : DiscData) : schurTransform H i * (H i+1) = H i-1 :=
    div_mul_cancel₀ _ (plus_one_ne_zero h i)
  exact herglotz_kernels_of_schur z w (fun i => schurTransform H i)
    (fun i => H i) hC A B hA hB (fun i j => (hAB i j).symm)

/-- Unconditional constructive unitary-resolvent realization for every normalized
positive-real bidisc function, from holomorphy and the scalar real-part bound. -/
theorem normalized_herglotz_resolvent {H : ℂ × ℂ → ℂ} (h : Normalized H) :
    ∃ (K L : Kernel DiscData) (hK : Fact K.PosSemidef) (hL : Fact L.PosSemidef),
      @ResolventModel H K L hK hL := by
  let z (p : DiscData) := p.val.1
  let w (p : DiscData) := p.val.2
  let o : DiscData := ⟨(0,0),by simp [unitBidisc]⟩
  have hz (i : DiscData) : ‖z i‖ < 1 := i.property.1
  have hw (i : DiscData) : ‖w i‖ < 1 := i.property.2
  obtain ⟨K,L,hK,hL,hKL⟩ := normalized_positive_kernels h
  let _ : Fact K.PosSemidef := ⟨hK⟩
  let _ : Fact L.PosSemidef := ⟨hL⟩
  exact ⟨K,L,inferInstance,inferInstance,
    resolvent_of_kernels o z w (fun i => H i) K L rfl rfl h.2.1 hz hw hKL⟩


/-- The same realization in the coordinate-pencil-first order used for
compression. A fixed change of the unit vector suffices at every point. -/
theorem normalized_herglotz_resolvent_reversed {H : ℂ × ℂ → ℂ} (h : Normalized H) :
    ∃ (K L : Kernel DiscData) (hK : Fact K.PosSemidef) (hL : Fact L.PosSemidef),
      letI := hK
      letI := hL
      ∃ (U : DoubleState K L ≃ₗᵢ[ℂ] DoubleState K L) (v : DoubleState K L),
        ‖v‖=1 ∧ ∀ p : DiscData, ∃ D : (DoubleState K L →L[ℂ] DoubleState K L)ˣ,
          (D : DoubleState K L →L[ℂ] DoubleState K L) =
            1-fullPencil K L p.val.1 p.val.2 * U.toContinuousLinearEquiv.toContinuousLinearMap ∧
          H p + 1 = 2*⟪v,(↑D⁻¹ : DoubleState K L →L[ℂ] DoubleState K L) v⟫_ℂ := by
  obtain ⟨K,L,hK,hL,model⟩ := normalized_herglotz_resolvent h
  let _ := hK
  let _ := hL
  obtain ⟨U,v,hv,vals⟩ := model
  refine ⟨K,L,hK,hL,U,U.symm v,(U.symm.norm_map v).trans hv,?_⟩
  intro p
  obtain ⟨D,hd,hD⟩ := vals p
  obtain ⟨J,hj,hJ⟩ := reverse_unitary_pencil U _ v D hd
  exact ⟨J,hj,by rw [hJ]; exact hD⟩

end Bidisc.Agler
#print axioms Bidisc.Agler.normalized_herglotz_resolvent

#print axioms Bidisc.Agler.normalized_herglotz_resolvent_reversed
