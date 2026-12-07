import HerglotzResolvent
import Mathlib.Analysis.Analytic.Constructions

/-! The two features in the Herglotz kernel decomposition have actual
complex-analytic extensions at the origin, obtained by applying a fixed
coordinate projection to an operator-valued convergent resolvent. -/
noncomputable section
namespace Bidisc.Agler
open Optim.BohrRadius Optim.BohrRadius.PositiveReal
open scoped InnerProductSpace
variable {ι : Type*}

private theorem fullPencil_linear (K L : Kernel ι) [Fact K.PosSemidef] [Fact L.PosSemidef]
    (z w : ℂ) : fullPencil K L z w =
      z • fullPencil K L 1 0 + w • fullPencil K L 0 1 := by
  ext1 x
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext <;> apply (WithLp.equiv 2 _).injective <;> apply Prod.ext
  · change z • x.fst.fst = z • ((1:ℂ) • x.fst.fst) + w • ((0:ℂ) • x.fst.fst)
    simp
  · change w • x.fst.snd = z • ((0:ℂ) • x.fst.snd) + w • ((1:ℂ) • x.fst.snd)
    simp
  · change z • x.snd.fst = z • ((1:ℂ) • x.snd.fst) + w • ((0:ℂ) • x.snd.fst)
    simp
  · change w • x.snd.snd = z • ((0:ℂ) • x.snd.snd) + w • ((1:ℂ) • x.snd.snd)
    simp

private theorem feature_gram (K : Kernel ι) [Fact K.PosSemidef] (i j : ι) :
    ⟪feature K i, feature K j⟫_ℂ = K i j 1 := by
  simp only [feature, RKHS.kerFun_inner, RKHS.kerFun_apply]
  rw [RKHS.OfKernel.kernel_ofKernel]
  simp

/-- Both feature functions are analytic at zero and their Gram matrices
satisfy the positive-real Agler identity at every pair of points. -/
theorem analytic_extensions_of_state (K L : Kernel DiscData) [Fact K.PosSemidef] [Fact L.PosSemidef]
    (o : DiscData) (U : DoubleState K L ≃ₗᵢ[ℂ] DoubleState K L)
    (hU : ∀ i : DiscData, U (WithLp.toLp 2 (variableState (fun p : DiscData => p.val.1)
      (fun p : DiscData => p.val.2) K L i,(0:State K L))) =
        WithLp.toLp 2 (state K L i-state K L o,0)) :
    ∃ (F : ℂ × ℂ → RKHS.OfKernel K) (G : ℂ × ℂ → RKHS.OfKernel L),
      AnalyticAt ℂ F (0,0) ∧ AnalyticAt ℂ G (0,0) ∧
      ∀ i : DiscData, F i=feature K i ∧ G i=feature L i := by
  classical
  let z (i : DiscData) := i.val.1
  let w (i : DiscData) := i.val.2
  let X : DoubleState K L →L[ℂ] DoubleState K L := U.toContinuousLinearEquiv.toContinuousLinearMap
  let d (i : DiscData) : DoubleState K L := WithLp.toLp 2 (state K L i,0)
  let Z (p : ℂ × ℂ) := fullPencil K L p.1 p.2
  let R (p : ℂ × ℂ) := Ring.inverse (1-X*Z p)
  let g (p : ℂ × ℂ) : DoubleState K L := R p (d o)
  have aZ : AnalyticAt ℂ Z (0,0) := by
    have ez : Z = (fun p : ℂ × ℂ =>
        p.1 • fullPencil K L 1 0 + p.2 • fullPencil K L 0 1) :=
      funext fun p => fullPencil_linear K L _ _
    rw [ez]
    exact (analyticAt_fst.smul analyticAt_const).add (analyticAt_snd.smul analyticAt_const)
  have hzero : X*Z (0,0) = 0 := by
    change X*fullPencil K L 0 0 = 0
    rw [fullPencil_linear K L 0 0,zero_smul ℂ (fullPencil K L 1 0),
      zero_smul ℂ (fullPencil K L 0 1),zero_add,mul_zero]
  have aR : AnalyticAt ℂ R (0,0) := by
    have ai := analyticAt_inverse_one_sub ℂ (DoubleState K L →L[ℂ] DoubleState K L)
    rw [← hzero] at ai
    have hXZ : AnalyticAt ℂ (fun p : ℂ × ℂ => X*Z p) (0,0) := analyticAt_const.mul aZ
    exact ai.comp (f := fun p : ℂ × ℂ => X*Z p) hXZ
  have ag : AnalyticAt ℂ g (0,0) :=
    ((ContinuousLinearMap.apply ℂ (DoubleState K L) (d o)).analyticAt _).comp aR
  let first := WithLp.fstL 2 ℂ (State K L) (State K L)
  let P := (WithLp.fstL 2 ℂ (RKHS.OfKernel K) (RKHS.OfKernel L)).comp first
  let Q := (WithLp.sndL 2 ℂ (RKHS.OfKernel K) (RKHS.OfKernel L)).comp first
  have inside (i : DiscData) : g i = d i := by
    have hX : ‖X‖ ≤ 1 := X.opNorm_le_bound zero_le_one (by intro v; simp [X])
    have hz : ‖Z i‖ ≤ max ‖z i‖ ‖w i‖ := block_norm _ _ (le_max_of_le_left (norm_nonneg _))
      (pencil_norm _ _) (pencil_norm _ _)
    have hXZ : ‖X*Z i‖ < 1 := (norm_mul_le X (Z i)).trans_lt
      ((mul_le_of_le_one_left (norm_nonneg _) hX).trans_lt (hz.trans_lt (max_lt i.property.1 i.property.2)))
    let D := Units.oneSub (X*Z i) hXZ
    have hd : (D : DoubleState K L →L[ℂ] DoubleState K L) = 1-X*Z i := Units.val_oneSub _ _
    have he : Z i (d i) = WithLp.toLp 2 (variableState z w K L i,0) := by
      apply (WithLp.equiv 2 _).injective
      apply Prod.ext
      · rfl
      · exact map_zero (pencil (z i) (w i))
    have hfix : (D : DoubleState K L →L[ℂ] DoubleState K L) (d i) = d o := by
      rw [hd]; change d i - U (Z i (d i)) = d o
      rw [he,hU i]
      apply (WithLp.equiv 2 _).injective
      apply Prod.ext
      · change state K L i - (state K L i-state K L o) = state K L o
        abel
      · simp [d]
    change (Ring.inverse (1-X*Z i)) (d o) = d i
    rw [← hd,Ring.inverse_unit,← hfix,← mul_apply_eq_comp,Units.inv_mul,one_apply_eq_self]
  have hP (k : DiscData) : P (g k) = feature K k := by rw [inside k]; rfl
  have hQ (k : DiscData) : Q (g k) = feature L k := by rw [inside k]; rfl
  exact ⟨fun p => P (g p),fun p => Q (g p),(P.analyticAt _).comp ag,
    (Q.analyticAt _).comp ag,fun i => ⟨hP i,hQ i⟩⟩

set_option maxHeartbeats 600000 in
theorem normalized_analytic_features_with_state {H : ℂ × ℂ → ℂ} (h : Normalized H) :
    ∃ (K L : Kernel DiscData) (hK : Fact K.PosSemidef) (hL : Fact L.PosSemidef),
      letI := hK
      letI := hL
      ∃ (F : ℂ × ℂ → RKHS.OfKernel K) (G : ℂ × ℂ → RKHS.OfKernel L),
        ∃ U : DoubleState K L ≃ₗᵢ[ℂ] DoubleState K L,
        let o : DiscData := ⟨(0,0),by simp [unitBidisc]⟩
        AnalyticAt ℂ F (0,0) ∧ AnalyticAt ℂ G (0,0) ∧
        (∀ i : DiscData, F i = feature K i ∧ G i = feature L i) ∧
        ‖state K L o‖=1 ∧ (∀ i : DiscData, H i+1=2*⟪state K L o,state K L i⟫_ℂ) ∧
        (∀ i : DiscData, U (WithLp.toLp 2 (variableState (fun p : DiscData => p.val.1)
          (fun p : DiscData => p.val.2) K L i,(0:State K L))) =
            WithLp.toLp 2 (state K L i-state K L o,0)) ∧ ∀ i j : DiscData,
          star (H i) + H j = 2 * ((1 - star i.val.1 * j.val.1) * ⟪F i,F j⟫_ℂ +
            (1 - star i.val.2 * j.val.2) * ⟪G i,G j⟫_ℂ) := by
  classical
  obtain ⟨K,L,hK,hL,hkern⟩ := normalized_positive_kernels h
  let _ : Fact K.PosSemidef := ⟨hK⟩
  let _ : Fact L.PosSemidef := ⟨hL⟩
  let o : DiscData := ⟨(0,0),by simp [unitBidisc]⟩
  let z (i : DiscData) := i.val.1
  let w (i : DiscData) := i.val.2
  obtain ⟨hn,hval,U,hU⟩ := unitary_of_positive_kernels o z w (fun i => H i) K L rfl rfl h.2.1 hkern
  obtain ⟨F,G,hF,hG,he⟩ := analytic_extensions_of_state K L o U hU
  refine ⟨K,L,inferInstance,inferInstance,F,G,U,?_⟩
  change AnalyticAt ℂ F (0,0) ∧ AnalyticAt ℂ G (0,0) ∧ _ 
  refine ⟨hF,hG,he,hn,hval,hU,?_⟩
  intro i j
  rw [(he i).1,(he j).1,(he i).2,(he j).2,feature_gram,feature_gram]
  exact hkern i j

theorem normalized_analytic_features {H : ℂ × ℂ → ℂ} (h : Normalized H) :
    ∃ (K L : Kernel DiscData) (hK : Fact K.PosSemidef) (hL : Fact L.PosSemidef),
      letI := hK
      letI := hL
      ∃ (F : ℂ × ℂ → RKHS.OfKernel K) (G : ℂ × ℂ → RKHS.OfKernel L),
        AnalyticAt ℂ F (0,0) ∧ AnalyticAt ℂ G (0,0) ∧ ∀ i j : DiscData,
          star (H i) + H j = 2 * ((1 - star i.val.1 * j.val.1) * ⟪F i,F j⟫_ℂ +
            (1 - star i.val.2 * j.val.2) * ⟪G i,G j⟫_ℂ) := by
  obtain ⟨K,L,hK,hL,F,G,_,hF,hG,_,_,_,_,hgram⟩ := normalized_analytic_features_with_state h
  exact ⟨K,L,hK,hL,F,G,hF,hG,hgram⟩

end Bidisc.Agler
#print axioms Bidisc.Agler.normalized_analytic_features

#print axioms Bidisc.Agler.normalized_analytic_features_with_state
