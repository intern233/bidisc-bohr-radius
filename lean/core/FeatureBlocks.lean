import CayleyNormalized
import StateResolvent
noncomputable section
namespace Bidisc.Agler
open ContinuousLinearMap Optim.BohrRadius Optim.BohrRadius.PositiveReal
open scoped InnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

def injectFirst : E →L[ℂ] SumSpace E F :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E F).symm.toContinuousLinearMap.comp (inl ℂ E F)
def injectSecond : F →L[ℂ] SumSpace E F :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E F).symm.toContinuousLinearMap.comp (inr ℂ E F)

def row₁ (M : SumSpace E F →L[ℂ] SumSpace E F) := (WithLp.fstL 2 ℂ E F).comp M
def row₂ (M : SumSpace E F →L[ℂ] SumSpace E F) := (WithLp.sndL 2 ℂ E F).comp M

private theorem expandRow {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (T : SumSpace E F →L[ℂ] G) (a : E) (b : F) (z w : ℂ) :
    T (WithLp.toLp 2 (z • a,w • b)) = z • ((T.comp injectFirst) a) +
      w • ((T.comp injectSecond) b) := by
  have split : WithLp.toLp 2 (z • a,w • b) =
      z • injectFirst (F:=F) a + w • injectSecond (E:=E) b := by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · change z • a = z • a+w • (0:E); simp
    · change w • b = z • (0:F)+w • b; simp
  rw [split,map_add,map_smul,map_smul]; rfl

variable {K L : Kernel DiscData} [Fact K.PosSemidef] [Fact L.PosSemidef]

def featureAction (U : DoubleState K L ≃ₗᵢ[ℂ] DoubleState K L) :=
  ((WithLp.fstL 2 ℂ (State K L) (State K L)).comp U.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (injectFirst (E:=State K L) (F:=State K L))

/-- These four blocks are induced by the very same unitary as the joint
holomorphic feature witness. The two equations give the mixed first-order
Taylor recurrence at the origin. -/
theorem feature_block_equations (o : DiscData) (U : DoubleState K L ≃ₗᵢ[ℂ] DoubleState K L)
    (F : ℂ × ℂ → RKHS.OfKernel K) (G : ℂ × ℂ → RKHS.OfKernel L)
    (hFG : ∀ i : DiscData, F i = feature K i ∧ G i = feature L i)
    (hU : ∀ i : DiscData, U (WithLp.toLp 2 (variableState (fun p : DiscData => p.val.1)
      (fun p : DiscData => p.val.2) K L i,(0:State K L))) =
        WithLp.toLp 2 (state K L i-state K L o,0)) (i : DiscData) :
    let M := featureAction U
    F i = F o + i.val.1 • (((row₁ M).comp injectFirst) (F i)) +
      i.val.2 • (((row₁ M).comp injectSecond) (G i)) ∧
    G i = G o + i.val.1 • (((row₂ M).comp injectFirst) (F i)) +
      i.val.2 • (((row₂ M).comp injectSecond) (G i)) := by
  let M := featureAction U
  have hm : M (WithLp.toLp 2 (i.val.1 • F i,i.val.2 • G i)) =
      state K L i-state K L o := by
    rw [(hFG i).1,(hFG i).2]
    exact congrArg (fun v : DoubleState K L => v.fst) (hU i)
  constructor
  · have hh := congrArg (fun v : State K L => v.fst) hm
    change row₁ M (WithLp.toLp 2 (i.val.1 • F i,i.val.2 • G i)) = feature K i-feature K o at hh
    rw [expandRow,← (hFG i).1,← (hFG o).1] at hh
    rw [add_assoc,hh]; abel
  · have hh := congrArg (fun v : State K L => v.snd) hm
    change row₂ M (WithLp.toLp 2 (i.val.1 • F i,i.val.2 • G i)) = feature L i-feature L o at hh
    rw [expandRow,← (hFG i).2,← (hFG o).2] at hh
    rw [add_assoc,hh]; abel

/-- The second copy in the unitary extension vanishes on every realized
input, including the separate base columns by continuation along the axes. -/
def unusedAction (U : DoubleState K L ≃ₗᵢ[ℂ] DoubleState K L) :=
  ((WithLp.sndL 2 ℂ (State K L) (State K L)).comp U.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (injectFirst (E:=State K L) (F:=State K L))

theorem unused_feature_blocks (o : DiscData) (U : DoubleState K L ≃ₗᵢ[ℂ] DoubleState K L)
    (F : ℂ × ℂ → RKHS.OfKernel K) (G : ℂ × ℂ → RKHS.OfKernel L)
    (hFG : ∀ i : DiscData, F i = feature K i ∧ G i = feature L i)
    (hU : ∀ i : DiscData, U (WithLp.toLp 2 (variableState (fun p : DiscData => p.val.1)
      (fun p : DiscData => p.val.2) K L i,(0:State K L))) =
        WithLp.toLp 2 (state K L i-state K L o,0)) (i : DiscData) :
    i.val.1 • (((unusedAction U).comp injectFirst) (F i)) +
      i.val.2 • (((unusedAction U).comp injectSecond) (G i)) = 0 := by
  rw [← expandRow,(hFG i).1,(hFG i).2]
  exact congrArg (fun v : DoubleState K L => v.snd) (hU i)

open Filter Topology in
private theorem axis_zero {V : Type*} [NormedAddCommGroup V] (f : ℂ → V)
    (hc : ContinuousAt f 0) (hz : ∀ t : ℂ, ‖t‖<1 → t≠0 → f t=0) : f 0=0 := by
  have hb : ∀ᶠ t : ℂ in 𝓝 (0:ℂ), ‖t‖<1 := by
    have hm : ∀ᶠ t in 𝓝 (0:ℂ), t ∈ Metric.ball (0:ℂ) 1 := Metric.ball_mem_nhds _ zero_lt_one
    exact hm.mono (fun _ ht => by simpa [Metric.mem_ball,dist_zero_right] using ht)
  have hn : ∀ᶠ t : ℂ in 𝓝[≠] (0:ℂ), t ≠ 0 := self_mem_nhdsWithin
  have eq : ∀ᶠ t : ℂ in 𝓝[≠] (0:ℂ), f t=0 :=
    ((hb.filter_mono nhdsWithin_le_nhds).and hn).mono (fun t ht => hz t ht.1 ht.2)
  exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' (eq.mono (fun _ h => h.symm)))

theorem unused_feature_base (F : ℂ × ℂ → RKHS.OfKernel K) (G : ℂ × ℂ → RKHS.OfKernel L)
    (hF : AnalyticAt ℂ F (0,0)) (hG : AnalyticAt ℂ G (0,0))
    (U : DoubleState K L ≃ₗᵢ[ℂ] DoubleState K L)
    (hv : ∀ i : DiscData, i.val.1 • (((unusedAction U).comp injectFirst) (F i)) +
      i.val.2 • (((unusedAction U).comp injectSecond) (G i)) = 0) :
    ((unusedAction U).comp injectFirst) (F (0,0))=0 ∧
      ((unusedAction U).comp injectSecond) (G (0,0))=0 := by
  constructor
  · apply axis_zero (fun t => ((unusedAction U).comp injectFirst) (F (t,0)))
    · have a : ContinuousAt (fun t : ℂ => (t,(0:ℂ))) 0 :=
        continuousAt_id.prodMk continuousAt_const
      have b : ContinuousAt (fun t : ℂ => F (t,0)) 0 := hF.continuousAt.comp_of_eq a rfl
      exact ((unusedAction U).comp injectFirst).continuous.continuousAt.comp b
    · intro t ht hn
      have eq := hv ⟨(t,0),ht,by simp⟩
      change t • _ + (0:ℂ) • _ = 0 at eq
      rw [zero_smul,add_zero] at eq
      exact (smul_eq_zero.mp eq).resolve_left hn
  · apply axis_zero (fun t => ((unusedAction U).comp injectSecond) (G (0,t)))
    · have a : ContinuousAt (fun t : ℂ => ((0:ℂ),t)) 0 :=
        continuousAt_const.prodMk continuousAt_id
      have b : ContinuousAt (fun t : ℂ => G (0,t)) 0 := hG.continuousAt.comp_of_eq a rfl
      exact ((unusedAction U).comp injectSecond).continuous.continuousAt.comp b
    · intro t ht hn
      have eq := hv ⟨(0,t),by simp,ht⟩
      change (0:ℂ) • _ + t • _ = 0 at eq
      rw [zero_smul,zero_add] at eq
      exact (smul_eq_zero.mp eq).resolve_left hn

/-- The full unitary image of a first-coordinate input is supported in the
first copy once its explicitly identified unused component vanishes. -/
theorem full_first_column (U : DoubleState K L ≃ₗᵢ[ℂ] DoubleState K L) (a : RKHS.OfKernel K)
    (h : ((unusedAction U).comp injectFirst) a=0) :
    U (injectFirst (injectFirst (F:=RKHS.OfKernel L) a)) = injectFirst
      (WithLp.toLp 2 (((row₁ (featureAction U)).comp injectFirst) a,
                       ((row₂ (featureAction U)).comp injectFirst) a)) := by
  apply (WithLp.equiv 2 _).injective
  exact Prod.ext rfl h

theorem full_second_column (U : DoubleState K L ≃ₗᵢ[ℂ] DoubleState K L) (b : RKHS.OfKernel L)
    (h : ((unusedAction U).comp injectSecond) b=0) :
    U (injectFirst (injectSecond (E:=RKHS.OfKernel K) b)) = injectFirst
      (WithLp.toLp 2 (((row₁ (featureAction U)).comp injectSecond) b,
                       ((row₂ (featureAction U)).comp injectSecond) b)) := by
  apply (WithLp.equiv 2 _).injective
  exact Prod.ext rfl h

end Bidisc.Agler
#print axioms Bidisc.Agler.feature_block_equations
