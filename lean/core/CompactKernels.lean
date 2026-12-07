import FiniteCone
import Mathlib.Topology.Instances.Matrix

/-! Finite-subset compactness for constrained pairs of scalar positive kernels.
The topology is pointwise, so no uniform bound over the point set is needed. -/
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator BigOperators
open Set Matrix

namespace Bidisc.KernelCompactness
variable {ι : Type*}
noncomputable section

theorem psd_of_finite_restrictions (A : Matrix ι ι ℂ)
    (h : ∀ s : Finset ι, (A.submatrix (fun i : s => (i:ι)) (fun i : s => (i:ι))).PosSemidef) :
    A.PosSemidef := by
  classical
  constructor
  · ext i j
    let s : Finset ι := {i,j}
    have hi : i ∈ s := by simp [s]
    have hj : j ∈ s := by simp [s]
    exact congrFun (congrFun (h s).1 ⟨i,hi⟩) ⟨j,hj⟩
  · intro x
    let s := x.support
    have hx := (h s).dotProduct_mulVec_nonneg (fun i : s => x i)
    simp only [dotProduct,mulVec,Pi.star_apply,submatrix_apply,Finset.mul_sum,← mul_assoc] at hx
    let F (i j : ι) := star (x i) * A i j * x j
    change 0 ≤ ∑ i : s, ∑ j : s, F i j at hx
    change 0 ≤ ∑ i ∈ s, ∑ j ∈ s, F i j
    have hh (i : ι) := Finset.sum_coe_sort s (F i)
    calc
      0 ≤ _ := hx
      _ = ∑ i : s, ∑ j ∈ s, F i j := Finset.sum_congr rfl (fun i _ => hh i)
      _ = _ := Finset.sum_coe_sort s (fun i => ∑ j ∈ s, F i j)

abbrev PairFun (ι : Type*) := (ι × ι) → ℂ × ℂ

def M₁ (P : PairFun ι) : Matrix ι ι ℂ := fun i j => (P (i,j)).1
def M₂ (P : PairFun ι) : Matrix ι ι ℂ := fun i j => (P (i,j)).2

def onSet (A B T : Matrix ι ι ℂ) (s : Finset ι) : Set (PairFun ι) :=
  {P | ((M₁ P).submatrix ((↑) : s → ι) ((↑) : s → ι)).PosSemidef ∧
       ((M₂ P).submatrix ((↑) : s → ι) ((↑) : s → ι)).PosSemidef ∧
       ∀ i j : s, A i j * (P (i,j)).1 + B i j * (P (i,j)).2 = T i j}

theorem onSet_closed (A B T : Matrix ι ι ℂ) (s : Finset ι) : IsClosed (onSet A B T s) := by
  classical
  have hm : IsClosed {P : Matrix s s ℂ | P.PosSemidef} := by
    simpa only [← Matrix.nonneg_iff_posSemidef, Set.Ici] using (isClosed_Ici : IsClosed (Ici (0 : Matrix s s ℂ)))
  have h₁ : Continuous (fun P : PairFun ι => (M₁ P).submatrix ((↑) : s → ι) ((↑) : s → ι)) :=
    continuous_matrix fun i j => (continuous_apply ((i:ι),(j:ι))).fst
  have h₂ : Continuous (fun P : PairFun ι => (M₂ P).submatrix ((↑) : s → ι) ((↑) : s → ι)) :=
    continuous_matrix fun i j => (continuous_apply ((i:ι),(j:ι))).snd
  have he : IsClosed {P : PairFun ι | ∀ i j : s, A i j * (P (i,j)).1 + B i j * (P (i,j)).2 = T i j} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (((continuous_apply ((i:ι),(j:ι))).fst.const_mul (A i j)).add
        ((continuous_apply ((i:ι),(j:ι))).snd.const_mul (B i j))) continuous_const
  exact (hm.preimage h₁).inter ((hm.preimage h₂).inter he)

theorem onSet_mono {A B T : Matrix ι ι ℂ} {s t : Finset ι} (hst : s ⊆ t) :
    onSet A B T t ⊆ onSet A B T s := by
  intro P h
  let e (i : s) : t := ⟨i,hst i.property⟩
  exact ⟨h.1.submatrix e, h.2.1.submatrix e,fun i j => h.2.2 (e i) (e j)⟩

/-- Each finite solution may use its own matrices. A single globally
positive pair then realizes all constraints at once. -/
theorem glue_bounded (A B T : Matrix ι ι ℂ) (cap : ι × ι → ℝ) (hc : ∀ p, 0 ≤ cap p)
    (hlocal : ∀ s : Finset ι, ∃ K L : Matrix s s ℂ,
      K.PosSemidef ∧ L.PosSemidef ∧
      (∀ i j : s, ‖K i j‖ ≤ cap (i,j) ∧ ‖L i j‖ ≤ cap (i,j)) ∧
      ∀ i j : s, A i j * K i j + B i j * L i j = T i j) :
    ∃ K L : Matrix ι ι ℂ, K.PosSemidef ∧ L.PosSemidef ∧
      (∀ i j, ‖K i j‖ ≤ cap (i,j) ∧ ‖L i j‖ ≤ cap (i,j)) ∧
      ∀ i j, A i j * K i j + B i j * L i j = T i j := by
  classical
  let box (p : ι × ι) : Set (ℂ × ℂ) :=
    Metric.closedBall 0 (cap p) ×ˢ Metric.closedBall 0 (cap p)
  let space := Set.pi Set.univ box
  have hcompact : IsCompact space := isCompact_univ_pi fun p =>
    (isCompact_closedBall (0:ℂ) _).prod (isCompact_closedBall (0:ℂ) _)
  have bound_iff (Q : PairFun ι) : Q ∈ space ↔ ∀ i j, ‖(Q (i,j)).1‖ ≤ cap (i,j) ∧ ‖(Q (i,j)).2‖ ≤ cap (i,j) := by
    simp [space,box,Set.mem_pi, Metric.mem_closedBall,dist_zero_right,Prod.forall]
  have finite : ∀ u : Finset (Finset ι), (space ∩ ⋂ s ∈ u, onSet A B T s).Nonempty := by
    intro u
    let t := u.biUnion id
    obtain ⟨K,L,hK,hL,hbound,heq⟩ := hlocal t
    let P : PairFun ι := fun p =>
      if hi : p.1 ∈ t then if hj : p.2 ∈ t then (K ⟨_,hi⟩ ⟨_,hj⟩,L ⟨_,hi⟩ ⟨_,hj⟩) else 0 else 0
    have hp (i j : t) : P (i,j) = (K i j,L i j) := by simp [P,i.property,j.property]
    have hbig : P ∈ onSet A B T t := by
      have h₁ : (M₁ P).submatrix ((↑) : t → ι) ((↑) : t → ι) = K := by ext i j; exact congrArg Prod.fst (hp i j)
      have h₂ : (M₂ P).submatrix ((↑) : t → ι) ((↑) : t → ι) = L := by ext i j; exact congrArg Prod.snd (hp i j)
      exact ⟨h₁.symm ▸ hK, h₂.symm ▸ hL, fun i j => by simpa only [hp] using heq i j⟩
    refine ⟨P, (bound_iff _).2 ?_, Set.mem_iInter₂.mpr ?_⟩
    · intro i j
      by_cases hi : i ∈ t <;> by_cases hj : j ∈ t
      · simpa only [hp ⟨i,hi⟩ ⟨j,hj⟩] using hbound ⟨i,hi⟩ ⟨j,hj⟩
      all_goals simp [P,hi,hj,hc]
    · intro s hs
      exact onSet_mono (fun _ hi => Finset.mem_biUnion.mpr ⟨s,hs,hi⟩) hbig
  obtain ⟨P,hb,hp⟩ := hcompact.inter_iInter_nonempty _ (onSet_closed A B T) finite
  have h := Set.mem_iInter.mp hp
  refine ⟨M₁ P,M₂ P,psd_of_finite_restrictions _ (fun s => (h s).1),
    psd_of_finite_restrictions _ (fun s => (h s).2.1), (bound_iff _).mp hb,?_⟩
  intro i j
  let s : Finset ι := {i,j}
  exact (h s).2.2 ⟨i,by simp [s]⟩ ⟨j,by simp [s]⟩

end
end Bidisc.KernelCompactness
