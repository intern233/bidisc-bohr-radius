import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Closedness of the finite-node bidisc Agler cone and its separating linear functional. -/
noncomputable section
open Set Filter
open scoped Topology ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Bidisc.FiniteAgler

/-- A linear image of a closed positive cone is closed if its kernel meets
    the cone only at the origin, in finite-dimensional (proper) source space. -/
theorem closed_image_cone {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : Set E} (hC : IsClosed C) (hscale : ∀ x ∈ C, ∀ t : ℝ, 0 < t → t • x ∈ C)
    (L : E →L[ℝ] F) (hzero : ∀ x ∈ C, L x = 0 → x = 0) : IsClosed (L '' C) := by
  classical
  let base := Metric.sphere (0:E) 1 ∩ C
  have normmem (x : E) (hx : x ∈ C) (hn : x ≠ 0) : (‖x‖⁻¹ : ℝ) • x ∈ base := by
    constructor
    · simp [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,hn]
    · exact hscale x hx _ (inv_pos.mpr (norm_pos_iff.mpr hn))
  have bound : ∃ d : ℝ, 0 < d ∧ ∀ x ∈ C, d*‖x‖ ≤ ‖L x‖ := by
    by_cases ne : base.Nonempty
    · obtain ⟨v,hv,m⟩ := ((isCompact_sphere (0:E) 1).inter_right hC).exists_isMinOn ne L.continuous.norm.continuousOn
      have hvpos : 0 < ‖L v‖ := by
        apply norm_pos_iff.mpr
        intro h
        have v0 := hzero v hv.2 h
        have hv1 : dist v 0 = 1 := hv.1
        simp [v0] at hv1
      refine ⟨_,hvpos,fun x hx => ?_⟩
      by_cases hn : x=0
      · simp [hn]
      · have h := (isMinOn_iff.mp m) _ (normmem x hx hn)
        simp only [map_smul,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm] at h
        exact (le_div_iff₀ (norm_pos_iff.mpr hn)).mp (by rwa [div_eq_inv_mul])
    · refine ⟨1,zero_lt_one,fun x hx => ?_⟩
      by_cases hn : x=0
      · simp [hn]
      · exact (ne ⟨_,normmem x hx hn⟩).elim
  obtain ⟨d,hd,hd'⟩ := bound
  apply IsSeqClosed.isClosed
  intro y l hy hyl
  choose x hx heq using hy
  obtain ⟨B,_,hB⟩ := (Metric.isBounded_range_of_tendsto y hyl).exists_pos_norm_le
  have xB (n : ℕ) : x n ∈ Metric.closedBall 0 (B/d) := by
    rw [Metric.mem_closedBall,dist_zero_right,le_div_iff₀ hd,mul_comm]
    have h := hd' (x n) (hx n)
    rw [heq n] at h
    exact h.trans (hB _ (Set.mem_range_self n))
  obtain ⟨v,_,φ,hφ,lim⟩ := (isCompact_closedBall (0:E) (B/d)).tendsto_subseq xB
  have hv := hC.mem_of_tendsto lim (Eventually.of_forall fun n => hx (φ n))
  refine ⟨v,hv,?_⟩
  apply tendsto_nhds_unique (L.continuous.continuousAt.tendsto.comp lim)
  simpa only [Function.comp_def,heq] using (hyl.comp hφ.tendsto_atTop)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Mat (ι : Type*) := Matrix ι ι ℂ

def coordWeight (z : ι → ℂ) (i j : ι) : ℂ := 1 - z i * conj (z j)

def blend (z w : ι → ℂ) : (Mat ι × Mat ι) →L[ℝ] Mat ι :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Mat ι × Mat ι) (F' := Mat ι) {
    toFun := fun P i j => coordWeight z i j * P.1 i j + coordWeight w i j * P.2 i j
    map_add' := by
      intro P Q; ext i j
      change coordWeight z i j * (P.1 i j + Q.1 i j) + coordWeight w i j * (P.2 i j + Q.2 i j) = _ + _
      ring
    map_smul' := by
      intro t P; ext i j
      change coordWeight z i j * (t • P.1 i j) + coordWeight w i j * (t • P.2 i j) = t • (_ + _)
      simp only [Algebra.smul_def]; ring }

def pairPSD : Set (Mat ι × Mat ι) := {P | P.1.PosSemidef ∧ P.2.PosSemidef}
def cone (z w : ι → ℂ) : Set (Mat ι) := blend z w '' pairPSD

private theorem pair_closed : IsClosed (pairPSD (ι := ι)) := by
  have h : IsClosed {P : Mat ι | P.PosSemidef} := by
    simpa only [← Matrix.nonneg_iff_posSemidef, Set.Ici] using (isClosed_Ici : IsClosed (Ici (0 : Mat ι)))
  exact (h.preimage continuous_fst).inter (h.preimage continuous_snd)

private theorem pair_smul {P : Mat ι × Mat ι} (hP : P ∈ pairPSD) {t : ℝ} (ht : 0 ≤ t) :
    t • P ∈ pairPSD := ⟨hP.1.smul ht,hP.2.smul ht⟩

private theorem pair_add {P Q : Mat ι × Mat ι} (hP : P ∈ pairPSD) (hQ : Q ∈ pairPSD) :
    P+Q ∈ pairPSD := ⟨hP.1.add hQ.1,hP.2.add hQ.2⟩

theorem cone_convex (z w : ι → ℂ) : Convex ℝ (cone z w) := by
  intro X hX Y hY a b ha hb _
  obtain ⟨P,hP,rfl⟩ := hX
  obtain ⟨Q,hQ,rfl⟩ := hY
  exact ⟨a • P+b • Q,pair_add (pair_smul hP ha) (pair_smul hQ hb),by simp⟩

private theorem weight_diag (z : ι → ℂ) (i : ι) :
    coordWeight z i i = ((1-‖z i‖^2 : ℝ):ℂ) := by
  simp [coordWeight,Complex.mul_conj,Complex.normSq_eq_norm_sq]

private theorem blend_zero {z w : ι → ℂ} (hz : ∀ i, ‖z i‖ < 1) (hw : ∀ i, ‖w i‖ < 1)
    (P : Mat ι × Mat ι) (hP : P ∈ pairPSD) (h : blend z w P = 0) : P = 0 := by
  have hd (i : ι) : P.1 i i = 0 ∧ P.2 i i = 0 := by
    have hi := congrArg (fun X : Mat ι => (X i i).re) h
    change (coordWeight z i i * P.1 i i + coordWeight w i i * P.2 i i).re = 0 at hi
    rw [weight_diag,weight_diag,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul] at hi
    have hc (x : ℂ) (hx : ‖x‖ < 1) : 0 < 1-‖x‖^2 := by nlinarith [norm_nonneg x]
    have h1 := (Complex.nonneg_iff.mp (hP.1.diag_nonneg (i := i)))
    have h2 := (Complex.nonneg_iff.mp (hP.2.diag_nonneg (i := i)))
    have hA := mul_nonneg (hc _ (hz i)).le h1.1
    have hB := mul_nonneg (hc _ (hw i)).le h2.1
    have eA : (P.1 i i).re = 0 := by
      by_contra! hn
      have := mul_pos (hc _ (hz i)) (lt_of_le_of_ne h1.1 (Ne.symm hn))
      linarith
    have eB : (P.2 i i).re = 0 := by
      by_contra! hn
      have := mul_pos (hc _ (hw i)) (lt_of_le_of_ne h2.1 (Ne.symm hn))
      linarith
    exact ⟨Complex.ext eA h1.2.symm,Complex.ext eB h2.2.symm⟩
  apply Prod.ext
  · apply hP.1.trace_eq_zero_iff.mp
    simp [Matrix.trace,Matrix.diag,fun i => (hd i).1]
  · apply hP.2.trace_eq_zero_iff.mp
    simp [Matrix.trace,Matrix.diag,fun i => (hd i).2]

set_option maxHeartbeats 400000 in
theorem cone_closed {z w : ι → ℂ} (hz : ∀ i, ‖z i‖ < 1) (hw : ∀ i, ‖w i‖ < 1) :
    IsClosed (cone z w) :=
by
  change IsClosed ((blend z w) '' (pairPSD (ι := ι)))
  apply closed_image_cone (E := Mat ι × Mat ι) (F := Mat ι) (C := pairPSD (ι := ι))
  · exact pair_closed
  · intro P hP t ht; exact pair_smul hP ht.le
  · exact blend_zero hz hw

theorem cone_zero (z w : ι → ℂ) : 0 ∈ cone z w :=
  ⟨0,⟨Matrix.PosSemidef.zero,Matrix.PosSemidef.zero⟩,map_zero _⟩

theorem cone_smul {z w : ι → ℂ} {X : Mat ι} (hX : X ∈ cone z w) {t : ℝ} (ht : 0 ≤ t) :
    t • X ∈ cone z w := by
  obtain ⟨P,hP,rfl⟩ := hX
  exact ⟨t • P,pair_smul hP ht,by simp⟩

theorem cone_add {z w : ι → ℂ} {X Y : Mat ι} (hX : X ∈ cone z w) (hY : Y ∈ cone z w) :
    X + Y ∈ cone z w := by
  obtain ⟨P,hP,rfl⟩ := hX
  obtain ⟨Q,hQ,rfl⟩ := hY
  exact ⟨P+Q,pair_add hP hQ,by simp⟩

/-- A failed finite Agler interpolation test admits a real-linear certificate
    negative at the failed test and nonnegative everywhere on the cone. -/
theorem separates {z w : ι → ℂ} (hz : ∀ i, ‖z i‖ < 1) (hw : ∀ i, ‖w i‖ < 1)
    {X : Mat ι} (hX : X ∉ cone z w) :
    ∃ L : Mat ι →L[ℝ] ℝ, L X < 0 ∧ ∀ Y ∈ cone z w, 0 ≤ L Y := by
  obtain ⟨L,a,hx,ha⟩ := geometric_hahn_banach_point_closed (cone_convex z w) (cone_closed hz hw) hX
  have hz' := ha 0 (cone_zero z w)
  rw [map_zero] at hz'
  refine ⟨L,hx.trans hz',fun Y hY => ?_⟩
  by_contra! hy
  let t := (1+|a|)/(-L Y)
  have ht : 0 < t := div_pos (by positivity) (by linarith)
  have ht' : t*L Y = -(1+|a|) := by dsimp [t]; field_simp [ne_of_lt hy] <;> ring
  have bad := ha _ (cone_smul hY ht.le)
  rw [map_smul,smul_eq_mul,ht'] at bad
  linarith [neg_abs_le a]

#print axioms separates

/-- Every positive matrix belongs to the finite Agler cone. The proof uses
    partial geometric sums of diagonal conjugations and closedness. -/
theorem psd_mem_cone {z w : ι → ℂ} (hz : ∀ i, ‖z i‖ < 1) (hw : ∀ i, ‖w i‖ < 1)
    {X : Mat ι} (hX : X.PosSemidef) : X ∈ cone z w := by
  let D (k : ℕ) := Matrix.diagonal (fun i : ι => (z i)^k)
  let S (n : ℕ) := ∑ k ∈ Finset.range n, D k * X * (D k).conjTranspose
  have hs (n : ℕ) : (S n).PosSemidef :=
    Matrix.posSemidef_sum _ (fun k _ => hX.mul_mul_conjTranspose_same (D k))
  let Y (n : ℕ) := blend z w (S n,0)
  have hy (n : ℕ) : Y n ∈ cone z w := ⟨(S n,0),⟨hs n,Matrix.PosSemidef.zero⟩,rfl⟩
  apply (cone_closed hz hw).mem_of_tendsto (f := Y) (b := atTop) _ (Eventually.of_forall hy)
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  let u := z i * conj (z j)
  have hu : ‖u‖ < 1 := by
    rw [show ‖u‖ = ‖z i‖*‖z j‖ by simp [u]]
    exact calc ‖z i‖ * ‖z j‖ ≤ 1 * ‖z j‖ := mul_le_mul_of_nonneg_right (hz i).le (norm_nonneg _)
         _ < 1 := by simpa using hz j
  have hterm (k : ℕ) : (D k * X * (D k).conjTranspose) i j = u^k * X i j := by
    simp only [D,Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul,Pi.star_apply,
      Complex.star_def,map_pow,u,mul_pow]; ring
  have hY (n : ℕ) : Y n i j = (1-u^n)*X i j := by
    change coordWeight z i j * S n i j + coordWeight w i j * (0:Mat ι) i j = _
    simp only [Matrix.zero_apply,mul_zero,add_zero,S,Matrix.sum_apply,hterm,← Finset.sum_mul,
      coordWeight,← mul_assoc,mul_neg_geom_sum,u]
  simp only [hY]
  simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hu).const_sub (1:ℂ)).mul_const (X i j)

#print axioms psd_mem_cone

/-- The rank-one Hermitian matrix of a vector on the interpolation nodes. -/
def rankOne (v : ι → ℂ) : Mat ι := Matrix.vecMulVec v (star v)

private theorem rankOne_psd (v : ι → ℂ) : (rankOne v).PosSemidef := Matrix.posSemidef_vecMulVec_self_star v

/-- A real linear separator yields a nonnegative quadratic form for which
    the two commuting coordinate multiplication maps are contractions. -/
theorem coordinate_contractions {z w : ι → ℂ} (hz : ∀ i, ‖z i‖ < 1) (hw : ∀ i, ‖w i‖ < 1)
    (L : Mat ι →L[ℝ] ℝ) (hL : ∀ X ∈ cone z w, 0 ≤ L X) (v : ι → ℂ) :
    0 ≤ L (rankOne v) ∧ L (rankOne (z*v)) ≤ L (rankOne v) ∧
    L (rankOne (w*v)) ≤ L (rankOne v) := by
  refine ⟨hL _ (psd_mem_cone hz hw (rankOne_psd v)),?_,?_⟩
  · have he : blend z w (rankOne v,0) = rankOne v - rankOne (z*v) := by
      ext i j
      change (1-z i*conj (z j))*(v i * conj (v j)) + coordWeight w i j * 0 =
        v i * conj (v j) - (z i * v i) * conj (z j * v j)
      rw [map_mul]; ring
    have hm : blend z w (rankOne v,0) ∈ cone z w :=
      ⟨_,⟨rankOne_psd v,Matrix.PosSemidef.zero⟩,rfl⟩
    have := hL _ hm
    rwa [he,map_sub,sub_nonneg] at this
  · have he : blend z w (0,rankOne v) = rankOne v - rankOne (w*v) := by
      ext i j
      change coordWeight z i j * 0 + (1-w i*conj (w j))*(v i * conj (v j)) =
        v i * conj (v j) - (w i * v i) * conj (w j * v j)
      rw [map_mul]; ring
    have hm : blend z w (0,rankOne v) ∈ cone z w :=
      ⟨_,⟨Matrix.PosSemidef.zero,rankOne_psd v⟩,rfl⟩
    have := hL _ hm
    rwa [he,map_sub,sub_nonneg] at this

/-- If the matrix `1 - fᵢ conj(fⱼ)` fails the Agler cone test, the two
    coordinate maps preserve the unit ball of a quadratic seminorm, while
    multiplication by the interpolation values increases that norm at `1`. -/
theorem quadratic_counterexample {z w f : ι → ℂ} (hz : ∀ i, ‖z i‖ < 1) (hw : ∀ i, ‖w i‖ < 1)
    (hf : (rankOne 1 - rankOne f) ∉ cone z w) :
    ∃ L : Mat ι →L[ℝ] ℝ, L (rankOne 1) < L (rankOne f) ∧ ∀ v : ι → ℂ,
    0 ≤ L (rankOne v) ∧ L (rankOne (z*v)) ≤ L (rankOne v) ∧
    L (rankOne (w*v)) ≤ L (rankOne v) := by
  obtain ⟨L, hneg, hpos⟩ := separates hz hw hf
  rw [map_sub,sub_neg] at hneg
  exact ⟨L,hneg,coordinate_contractions hz hw L hpos⟩

#print axioms quadratic_counterexample

end Bidisc.FiniteAgler
