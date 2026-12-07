import DirectionalResolvent

noncomputable section
namespace Bohr135.Bootstrap
open Optim.BohrRadius Optim.BohrRadius.PositiveReal Bidisc.Agler
open scoped InnerProductSpace

private theorem block_scalar {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (x : ℂ) (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    block (x • A) (x • B) = x • block A B := by
  apply ContinuousLinearMap.ext
  intro v
  rfl

theorem fullPencil_slice (K L : Kernel DiscData) [Fact K.PosSemidef] [Fact L.PosSemidef]
    (x ζ : ℂ) : fullPencil K L (x*ζ) x = x • fullPencil K L ζ 1 := by
  simp only [fullPencil,pencil,← smul_smul,one_smul,← block_scalar]

theorem fullPencil_bound (K L : Kernel DiscData) [Fact K.PosSemidef] [Fact L.PosSemidef]
    {ζ : ℂ} (hζ : ‖ζ‖≤1) : ‖fullPencil K L ζ 1‖≤1 := by
  apply block_norm _ _ zero_le_one <;>
    exact (pencil_norm _ _).trans (max_le hζ (by simp))

theorem directional_coefficient_of_model {H : ℂ × ℂ → ℂ} {b : ℕ → ℕ → ℂ}
    (hH : Normalized H) (hb : HasBidiscCoefficients H b) (K L : Kernel DiscData)
    [Fact K.PosSemidef] [Fact L.PosSemidef]
    (U : DoubleState K L ≃ₗᵢ[ℂ] DoubleState K L) (v : DoubleState K L)
    (hval : ∀ p : DiscData, ∃ D : (DoubleState K L →L[ℂ] DoubleState K L)ˣ,
      (D : DoubleState K L →L[ℂ] DoubleState K L) =
        1-U.toContinuousLinearEquiv.toContinuousLinearMap * fullPencil K L p.val.1 p.val.2 ∧
      H p + 1 = 2*⟪v,(↑D⁻¹ : DoubleState K L →L[ℂ] DoubleState K L) v⟫_ℂ)
    (ζ : ℂ) (hζ : ‖ζ‖≤1) (n : ℕ) (hn : 0<n) :
    sliceCoeff b ζ n = 2*⟪v,((U.toContinuousLinearEquiv.toContinuousLinearMap*
      fullPencil K L ζ 1)^n) v⟫_ℂ := by
  let ρ := (innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ (DoubleState K L) v)
  let V := U.toContinuousLinearEquiv.toContinuousLinearMap
  have hV : ‖V‖≤1 := V.opNorm_le_bound zero_le_one fun x => by simp [V]
  apply scalar_resolvent_layer hH hb ζ hζ (V*fullPencil K L ζ 1)
    ((norm_mul_le _ _).trans ((mul_le_mul hV (fullPencil_bound K L hζ)
      (norm_nonneg _) zero_le_one).trans (by norm_num))) ρ _ n hn
  intro x hx
  let p : DiscData := ⟨(x*ζ,x), (by
    constructor
    · change ‖x*ζ‖<1
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hζ).trans_lt hx
    · exact hx)⟩
  obtain ⟨D,hd,hD⟩ := hval p
  refine ⟨D,?_,hD⟩
  change (D:DoubleState K L →L[ℂ] DoubleState K L)=1-V*fullPencil K L (x*ζ) x at hd
  rw [hd,fullPencil_slice,mul_smul_comm]

theorem normalized_directional_coefficients {H : ℂ × ℂ → ℂ} {b : ℕ → ℕ → ℂ}
    (hH : Normalized H) (hb : HasBidiscCoefficients H b) :
    ∃ (K L : Kernel DiscData) (hK : Fact K.PosSemidef) (hL : Fact L.PosSemidef),
      letI := hK
      letI := hL
      ∃ (U : DoubleState K L ≃ₗᵢ[ℂ] DoubleState K L) (v : DoubleState K L),
        ‖v‖=1 ∧ ∀ (ζ : ℂ), ‖ζ‖≤1 → ∀ n : ℕ, 0<n →
          sliceCoeff b ζ n = 2*⟪v,((U.toContinuousLinearEquiv.toContinuousLinearMap*
            fullPencil K L ζ 1)^n) v⟫_ℂ := by
  obtain ⟨K,L,hK,hL,U,v,hv,hval⟩ := normalized_herglotz_resolvent hH
  letI := hK
  letI := hL
  exact ⟨K,L,hK,hL,U,v,hv,directional_coefficient_of_model hH hb K L U v hval⟩

#print axioms normalized_directional_coefficients
end Bohr135.Bootstrap
