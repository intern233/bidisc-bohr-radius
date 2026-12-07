import PositiveKernels
import Mathlib.Analysis.Normed.Ring.Units

open scoped InnerProductSpace
namespace Bidisc.Agler
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
abbrev SumSpace (E F : Type*) := WithLp 2 (E × F)

private theorem block_bound (A : E →L[ℂ] E) (B : F →L[ℂ] F) {c : ℝ} (hc : 0 ≤ c)
    (ha : ‖A‖ ≤ c) (hb : ‖B‖ ≤ c) (x : SumSpace E F) :
    ‖WithLp.toLp 2 (A x.fst, B x.snd)‖ ≤ c * ‖x‖ := by
  have h1 := (A.le_opNorm x.fst).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have h2 := (B.le_opNorm x.snd).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  rw [WithLp.prod_norm_sq_eq_of_L2,mul_pow,WithLp.prod_norm_sq_eq_of_L2,mul_add]
  change ‖A x.fst‖^2 + ‖B x.snd‖^2 ≤ c^2*‖x.fst‖^2 + c^2*‖x.snd‖^2
  exact add_le_add (by simpa only [mul_pow] using (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).2 h1)
    (by simpa only [mul_pow] using (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).2 h2)

def block (A : E →L[ℂ] E) (B : F →L[ℂ] F) : SumSpace E F →L[ℂ] SumSpace E F :=
  ((A.toLinearMap.prodMap B.toLinearMap).withLpMap 2).mkContinuous (max ‖A‖ ‖B‖)
    (block_bound A B (le_max_of_le_left (norm_nonneg _)) (le_max_left _ _) (le_max_right _ _))

theorem block_norm (A : E →L[ℂ] E) (B : F →L[ℂ] F) {c : ℝ} (hc : 0 ≤ c)
    (ha : ‖A‖ ≤ c) (hb : ‖B‖ ≤ c) : ‖block A B‖ ≤ c :=
  (block A B).opNorm_le_bound hc (block_bound A B hc ha hb)

def pencil (z w : ℂ) : SumSpace E F →L[ℂ] SumSpace E F :=
  block (z • ContinuousLinearMap.id ℂ E) (w • ContinuousLinearMap.id ℂ F)

private theorem norm_identity (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] : ‖ContinuousLinearMap.id ℂ G‖ ≤ 1 :=
  (ContinuousLinearMap.id ℂ G).opNorm_le_bound zero_le_one (by simp)

theorem pencil_norm (z w : ℂ) : ‖pencil (E:=E) (F:=F) z w‖ ≤ max ‖z‖ ‖w‖ := by
  apply block_norm _ _ (le_max_of_le_left (norm_nonneg z))
  · rw [norm_smul]; exact (mul_le_of_le_one_right (norm_nonneg z) (norm_identity E)).trans (le_max_left _ _)
  · rw [norm_smul]; exact (mul_le_of_le_one_right (norm_nonneg w) (norm_identity F)).trans (le_max_right _ _)

variable {ι : Type*}
abbrev DoubleState (K L : Kernel ι) [Fact K.PosSemidef] [Fact L.PosSemidef] :=
  SumSpace (State K L) (State K L)

def fullPencil (K L : Kernel ι) [Fact K.PosSemidef] [Fact L.PosSemidef] (z w : ℂ) :
    DoubleState K L →L[ℂ] DoubleState K L :=
  block (pencil z w) (pencil z w)

/-- A single unitary and a single state realize every value of H as a
matrix coefficient of the inverse of 1-UZ. -/
theorem resolvent_of_kernels (o : ι) (z w H : ι → ℂ)
    (K L : Kernel ι) [Fact K.PosSemidef] [Fact L.PosSemidef]
    (hz : z o = 0) (hw : w o = 0) (hH : H o = 1)
    (zbt : ∀ i, ‖z i‖ < 1) (wbt : ∀ i, ‖w i‖ < 1)
    (hk : ∀ i j, star (H i) + H j = 2 *
      ((1 - star (z i) * z j) * K i j 1 + (1 - star (w i) * w j) * L i j 1)) :
    ∃ (U : DoubleState K L ≃ₗᵢ[ℂ] DoubleState K L) (v : DoubleState K L),
      ‖v‖=1 ∧ ∀ i, ∃ D : (DoubleState K L →L[ℂ] DoubleState K L)ˣ,
        (D : DoubleState K L →L[ℂ] DoubleState K L) =
          1 - U.toContinuousLinearEquiv.toContinuousLinearMap * fullPencil K L (z i) (w i) ∧
        H i + 1 = 2 * ⟪v, (↑D⁻¹ : DoubleState K L →L[ℂ] DoubleState K L) v⟫_ℂ := by
  obtain ⟨hn,hval,U,hU⟩ := unitary_of_positive_kernels o z w H K L hz hw hH hk
  let v : DoubleState K L := WithLp.toLp 2 (state K L o,0)
  refine ⟨U,v,?_,?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [v,WithLp.prod_norm_sq_eq_of_L2,hn]
  intro i
  let X : DoubleState K L →L[ℂ] DoubleState K L := U.toContinuousLinearEquiv.toContinuousLinearMap
  let Z := fullPencil K L (z i) (w i)
  let g : DoubleState K L := WithLp.toLp 2 (state K L i,0)
  have hX : ‖X‖ ≤ 1 := X.opNorm_le_bound zero_le_one (by intro x; simp [X])
  have hZ : ‖Z‖ ≤ max ‖z i‖ ‖w i‖ := block_norm _ _ (le_max_of_le_left (norm_nonneg _))
    (pencil_norm _ _) (pencil_norm _ _)
  have hXZ : ‖X*Z‖ < 1 := (norm_mul_le X Z).trans_lt
    ((mul_le_of_le_one_left (norm_nonneg Z) hX).trans_lt (hZ.trans_lt (max_lt (zbt i) (wbt i))))
  let D := Units.oneSub (X*Z) hXZ
  have hd : (D : DoubleState K L →L[ℂ] DoubleState K L) = 1-X*Z := Units.val_oneSub _ _
  refine ⟨D,hd,?_⟩
  have hg : (D : DoubleState K L →L[ℂ] DoubleState K L) g = v := by
    rw [hd]; change g - U (Z g) = v
    have he : Z g = WithLp.toLp 2 (variableState z w K L i,0) := by
      apply (WithLp.equiv 2 _).injective
      apply Prod.ext
      · rfl
      · change pencil (z i) (w i) (0 : State K L) = 0
        exact map_zero _
    rw [he,hU i]
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · change state K L i - (state K L i-state K L o) = state K L o
      abel
    · simp [g,v]
  have hg' : (↑D⁻¹ : DoubleState K L →L[ℂ] DoubleState K L) v = g := by
    rw [← hg,← mul_apply_eq_comp,Units.inv_mul,one_apply_eq_self]
  rw [hg',hval i]
  simp [v,g,WithLp.prod_inner_apply]

#print axioms resolvent_of_kernels
end
end Bidisc.Agler
