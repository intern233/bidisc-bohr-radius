import SCType
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.NormNum
namespace BidiscBohr.Support.Reindex
open SC
abbrev I := Nat × Nat
def additions (N : Nat) := (simplex N).flatMap fun p =>
  (simplex (N-p.1-p.2)).map fun t => (p,t)
def decompositions (N : Nat) := (simplex N).flatMap fun v =>
  (rectIndices v.1 v.2).map fun p => (p,(v.1-p.1,v.2-p.2))
def key (p : I × I) : Nat := ((p.1.1*16+p.1.2)*16+p.2.1)*16+p.2.2
def degrees (N : Nat) := (List.range (N+1)).flatMap fun n => (List.range (n+1)).map fun j => (j,n-j)
private theorem tagged {α β : Type*} {l : List α} (hl : l.Nodup) (f : α → List β)
    (tag : β → α) (nd : ∀ a, (f a).Nodup) (inv : ∀ a b, b∈f a → tag b=a) : (l.flatMap f).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun a _ => nd a,hl.imp ?_⟩
  intro i j hij x hx hy
  exact hij ((inv i x hx).symm.trans (inv j x hy))

private theorem tag_pairs {α β : Type*} {l : List α} (hl : l.Nodup) (v : α → List β) (hv : ∀ a,(v a).Nodup) :
    (l.flatMap (fun a => (v a).map fun b => (a,b))).Nodup := by
  apply tagged hl _ Prod.fst
  · intro a; apply (hv a).map; intro x y h; exact congrArg Prod.snd h
  · intro a b hb; obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb; rfl

private theorem simple_nd (n : Nat) : (simplex n).Nodup :=
  tag_pairs List.nodup_range _ (fun _ => List.nodup_range)
private theorem rect_nd (j k : Nat) : (rectIndices j k).Nodup :=
  tag_pairs List.nodup_range _ (fun _ => List.nodup_range)
private theorem sm (n : Nat) (p : I) : p ∈ simplex n ↔ p.1+p.2≤n := by
  rcases p with ⟨i,j⟩
  simp [simplex,List.mem_flatMap]
  omega
private theorem rm (j k : Nat) (p : I) : p ∈ rectIndices j k ↔ p.1≤j ∧ p.2≤k := by
  rcases p with ⟨u,v⟩; simp [rectIndices,List.mem_flatMap];omega

private theorem add_nd (n : Nat) : (additions n).Nodup :=
  tag_pairs (simple_nd n) _ (fun _ => simple_nd _)

private theorem dec_nd (n : Nat) : (decompositions n).Nodup := by
  apply tagged (simple_nd n) _ (fun p => (p.1.1+p.2.1,p.1.2+p.2.2))
  · intro p
    apply (rect_nd _ _).map; intro i j h; exact congrArg Prod.fst h
  · intro q p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have h := (rm _ _ _).mp hi
    exact Prod.ext (Nat.add_sub_of_le h.1) (Nat.add_sub_of_le h.2)

theorem perm (n : Nat) : (additions n).Perm (decompositions n) := by
  apply (List.perm_ext_iff_of_nodup (add_nd n) (dec_nd n)).mpr
  rintro ⟨⟨i,j⟩,⟨k,l⟩⟩
  simp only [additions,decompositions,List.mem_flatMap,List.mem_map,Prod.exists,Prod.mk.injEq,exists_and_left,sm,rm]
  constructor
  · rintro ⟨a,b,hab,c,d,hcd,⟨rfl,rfl⟩,rfl,rfl⟩
    exact ⟨a+c,b+d,by omega,a,b,⟨by omega,by omega⟩,⟨rfl,rfl⟩,by omega,by omega⟩
  · rintro ⟨a,b,hab,c,d,⟨hx,hy⟩,⟨rfl,rfl⟩,rfl,rfl⟩
    exact ⟨c,d,by omega,a-c,b-d,by omega,⟨rfl,rfl⟩,rfl,rfl⟩
theorem perm12 : (additions 12).Perm (decompositions 12) := perm 12
theorem degrees12 : (simplex 12).Perm (degrees 12) := by
  exact List.isPerm_iff.mp (by decide +kernel)
end BidiscBohr.Support.Reindex
