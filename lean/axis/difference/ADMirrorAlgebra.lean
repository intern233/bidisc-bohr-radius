import ADMirrorBase
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

namespace Bohr135.Axis.Raw.Difference

private theorem negT (a b : I) : a.neg.times b = (a.times b).neg := by
  cases a with | mk l u =>
  cases b with | mk v w =>
  unfold I.times I.neg I.down I.up
  simp only [Int.neg_mul, min_neg_neg, max_neg_neg, neg_neg]
  congr 3 <;> ac_rfl

private theorem negP (a b : I) : a.neg.plus b.neg=(a.plus b).neg := by
  cases a;cases b
  simp [I.neg,I.plus,add_comm]

private theorem negS (a b : I) : a.neg.minus b.neg=(a.minus b).neg := by
  cases a;cases b
  simp [I.neg,I.minus,sub_eq_add_neg,add_comm]

theorem reflect_times (c : Nat) (a b : Z) : times (reflect c a) b=reflect c (times a b) := by
  unfold reflect
  split <;> rename_i h
  · simp only [times,negate,negT,negP,negS]
  · rfl

theorem reflect_plus (c : Nat) (a b : Z) : plus (reflect c a) (reflect c b)=reflect c (plus a b) := by
  unfold reflect
  split <;> rename_i h
  · simp only [plus,negate,negP]
  · rfl

theorem reflect_sum {α : Type} (c : Nat) (l : List α) (f : α → Z) :
    sumZ l (fun t => reflect c (f t)) = reflect c (sumZ l f) := by
  induction l with
  | nil => by_cases h:c=2 <;> simp [sumZ,reflect,h,negate,zero,constZero,I.point,I.neg]
  | cons t l ih =>
    change plus _ (sumZ l _) = reflect c (plus _ (sumZ l _))
    rw [ih,reflect_plus]

def lanes (z : Z) : Int × Int × Int × Int := (z.1.lo,z.1.hi,z.2.lo,z.2.hi)
private theorem lanes_inj {a b : Z} (h : lanes a=lanes b) : a=b := by
  obtain ⟨⟨l,u⟩,⟨v,w⟩⟩ := a
  obtain ⟨⟨l',u'⟩,⟨v',w'⟩⟩ := b
  simpa [lanes,and_assoc] using h

private theorem lanes_sum {α : Type} (l : List α) (f : α → Z) :
    lanes (sumZ l f) = (l.map (fun t => lanes (f t))).sum := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    change lanes (f t)+lanes (sumZ l f)=lanes (f t)+(l.map (fun t => lanes (f t))).sum
    rw [ih]

theorem perm_sumZ {α : Type} {l m : List α} (hm : l.Perm m) (f : α → Z) : sumZ l f=sumZ m f := by
  apply lanes_inj
  rw [lanes_sum,lanes_sum]
  exact (hm.map (fun x => lanes (f x))).sum_eq

theorem sumZ_congr {α : Type} {f g : α → Z} {l : List α}
    (h : ∀ x∈l, f x=g x) : sumZ l f=sumZ l g := by
  unfold sumZ
  rw [List.map_congr_left h]

end Bohr135.Axis.Raw.Difference
