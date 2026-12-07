import PhaseGridSound
import GaussianRealification
import PhaseRecipes
open scoped BigOperators MatrixOrder ComplexOrder
open Matrix
namespace BidiscBohr.Certificate.FrozenPhase
open KernelMatrix

def componentEntry (r : Recipe) (imag : Bool) (i j : Nat) : Int :=
  (r.terms.map (fun t => if t.imag=imag then t.weight*basisEntry t.basis (i+r.cut) (j+r.cut) else 0)).sum

def component (r : Recipe) (imag : Bool) := complexify (restrict (66-r.cut) (componentEntry r imag))

def submittedPencil (r : Recipe) := component r false + Complex.I • component r true

theorem oblique_block {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y : Matrix ι ι ℂ}
    (h : (Matrix.fromBlocks X (-Y) Y X).PosSemidef) : (X+Complex.I • Y).PosSemidef := by
  apply posSemidef_of_realification _ h
  ext i j
  exact h.isHermitian.apply (Sum.inl i) (Sum.inr j)

theorem recipe_block_eval (r : Recipe) (h : r.doubled=true) (s t : Bool)
    (i j : Fin (66-r.cut)) :
    originalPhaseInteger r ((if s then 66-r.cut else 0)+i) ((if t then 66-r.cut else 0)+j) =
    if s=t then componentEntry r false i j else
      if s then componentEntry r true i j else -componentEntry r true i j := by
  let m := 66-r.cut
  have hi := i.isLt; have hj := j.isLt
  have hni : ¬(m+i.val<m) := by omega
  have hnj : ¬(m+j.val<m) := by omega
  have hr (ts : List Term) :
    ((ts.map fun z => z.weight*realBasis r.cut true z.imag z.basis ((if s then m else 0)+i)
      ((if t then m else 0)+j)).sum) =
      if s=t then (ts.map (fun z => if z.imag=false then z.weight*basisEntry z.basis (i+r.cut) (j+r.cut) else 0)).sum
      else if s then (ts.map (fun z => if z.imag=true then z.weight*basisEntry z.basis (i+r.cut) (j+r.cut) else 0)).sum
      else -(ts.map (fun z => if z.imag=true then z.weight*basisEntry z.basis (i+r.cut) (j+r.cut) else 0)).sum := by
    induction ts with
    | nil => cases s <;> cases t <;> simp
    | cons z zs ih =>
      rcases z with ⟨k,im,w⟩
      cases s <;> cases t <;> cases im <;>
        simp [realBasis,m,hi,hj,Nat.not_lt.mpr (Nat.le_add_right _ _),Nat.add_sub_cancel_left] at ih ⊢ <;> omega
  simp only [originalPhaseInteger,componentEntry,h]
  exact hr r.terms

theorem submitted_complex_of_doubled (r : Recipe) (h : r.doubled=true)
    (hc : (complexify (restrict (dim r) (originalPhaseInteger r))).PosSemidef) :
    (submittedPencil r).PosSemidef := by
  let m := 66-r.cut
  have he : m+m=dim r := by simp [dim,m,h,two_mul]
  let e : Fin m ⊕ Fin m ≃ Fin (dim r) := finSumFinEquiv.trans (finCongr he)
  have hM := hc.submatrix e
  have eqB : (complexify (restrict (dim r) (originalPhaseInteger r))).submatrix e e =
      Matrix.fromBlocks (component r false) (-(component r true)) (component r true) (component r false) := by
    ext a b
    rcases a with i|i <;> rcases b with j|j
    · have ht := recipe_block_eval r h false false i j
      change (originalPhaseInteger r i j:ℂ)=(componentEntry r false i j:ℂ)
      exact_mod_cast (by simpa using ht : originalPhaseInteger r i j=componentEntry r false i j)
    · have ht := recipe_block_eval r h false true i j
      change (originalPhaseInteger r i (m+j.val):ℂ)= -((componentEntry r true i j:ℤ):ℂ)
      exact_mod_cast (by simpa [m] using ht : originalPhaseInteger r i (m+j.val)= -componentEntry r true i j)
    · have ht := recipe_block_eval r h true false i j
      change (originalPhaseInteger r (m+i.val) j:ℂ)=(componentEntry r true i j:ℂ)
      exact_mod_cast (by simpa [m] using ht : originalPhaseInteger r (m+i.val) j=componentEntry r true i j)
    · have ht := recipe_block_eval r h true true i j
      change (originalPhaseInteger r (m+i.val) (m+j.val):ℂ)=(componentEntry r false i j:ℂ)
      exact_mod_cast (by simpa [m] using ht : originalPhaseInteger r (m+i.val) (m+j.val)=componentEntry r false i j)
  rw [eqB] at hM
  exact oblique_block hM

theorem submitted_complex_of_real (r : Recipe) (h : r.doubled=false)
    (hi : ∀ t∈r.terms,t.imag=false)
    (hc : (complexify (restrict (dim r) (originalPhaseInteger r))).PosSemidef) :
    (submittedPencil r).PosSemidef := by
  have he : 66-r.cut=dim r := by simp [dim,h]
  let e := finCongr he
  have hM := hc.submatrix e
  have h0 : component r true=0 := by
    ext i j
    change ((componentEntry r true i j:ℤ):ℂ)=0
    have hz : componentEntry r true i j=0 := by
      unfold componentEntry
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
      simp [hi t ht]
    rw [hz]; exact Int.cast_zero
  have hm : (complexify (restrict (dim r) (originalPhaseInteger r))).submatrix e e=component r false := by
    ext i j
    change ((originalPhaseInteger r i j:ℤ):ℂ)=((componentEntry r false i j:ℤ):ℂ)
    congr 1
    unfold originalPhaseInteger componentEntry
    congr 1
    apply List.map_congr_left
    intro t ht
    simp [realBasis,h,hi t ht,i.isLt,j.isLt]
  rw [hm] at hM
  simpa only [submittedPencil,h0,smul_zero,add_zero] using hM

end BidiscBohr.Certificate.FrozenPhase
