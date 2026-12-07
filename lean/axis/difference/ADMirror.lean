import ADMirrorAlgebra
import Mathlib.Data.List.Perm.Basic
namespace Bohr135.Axis.Raw.Difference
private theorem eqz {a b : Z} : eqZ a b=true ↔ a=b := by
  obtain ⟨⟨l,u⟩,⟨v,w⟩⟩ := a
  obtain ⟨⟨l',u'⟩,⟨v',w'⟩⟩ := b
  simp [eqZ,eqI,and_assoc]
private theorem band_at {f : Nat → Nat → Bool} {j k : Nat}
    (h : band (j+k) f = true) : f j k=true := by
  have m := List.all_eq_true.mp h j (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_cancel_left] using m

private theorem phase_sym {w : Witness} (h : ∀ d, d<11 → mirrors w d=true)
    {j k : Nat} (hj : j+k≤10) :
    getZ w.phases j k=getZ w.phases k j := by
  exact eqz.mp (Bool.and_eq_true_iff.mp (band_at (h (j+k) (by omega)))).1

private theorem pairs_sym {w : Witness} (h : ∀ d, d<11 → mirrors w d=true)
    {j k c : Nat} (hj : j+k≤10) (hc : 2≤c) (hu : c<4) :
    getZ (w.polys c) j k=reflect c (getZ (w.polys (3-c)) k j) ∧
    (j+k<10 → getZ (w.moments c) j k=reflect c (getZ (w.moments (3-c)) k j)) := by
  have e := (Bool.and_eq_true_iff.mp (band_at (h (j+k) (by omega)))).2
  have a := List.all_eq_true.mp e (c-2) (List.mem_range.mpr (by omega))
  simp only [show c-2+2=c by omega,Bool.and_eq_true] at a
  refine ⟨eqz.mp a.1,?_⟩
  intro hn
  exact eqz.mp ((Bool.or_eq_true_iff.mp a.2).resolve_left (by simp;omega))

private theorem nc_degree {n : Nat} (hn : n≤10) {t : Nat×Nat} (h : t∈nonconstant n) : t.1+t.2≤n := by
  have a : ∀ d : Fin 11, (nonconstant d).all (fun u => decide (u.1+u.2≤d.val))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (a ⟨n, by omega⟩) t h)

private theorem flipList {n : Nat} (hn : n≤10) : ((nonconstant n).map Prod.swap).Perm (nonconstant n) := by
  have H : ∀ n : Fin 11, ((nonconstant n).map Prod.swap).Perm (nonconstant n) := by decide +kernel
  exact H ⟨n,by omega⟩

private theorem sum_map {α β : Type} (l : List α) (g : α → β) (f : β → Z) :
    sumZ (l.map g) f=sumZ l (fun t => f (g t)) := by simp only [sumZ,List.map_map,Function.comp_def]

theorem wm_swapped {w : Witness} (h : ∀ d, d<11 → mirrors w d=true)
    {j k c : Nat} (hj : j+k<10) (hc : 2≤c) (hu : c<4) :
    wm w c j k=reflect c (wm w (3-c) k j) := by
  let n := 10-j-k
  let f := fun a : Idx => times (getZ (w.polys c) a.1 a.2) (getZ w.phases (j+a.1) (k+a.2))
  let g := fun a : Idx => times (getZ (w.polys (3-c)) a.1 a.2) (getZ w.phases (k+a.1) (j+a.2))
  have n' : 10-k-j=n := by dsimp only [n];omega
  unfold wm
  rw [n']
  change sumZ (nonconstant n) f=reflect c (sumZ (nonconstant n) g)
  rw [←reflect_sum,←perm_sumZ (flipList (show n≤10 by dsimp only [n];omega)) f,sum_map]
  apply sumZ_congr
  intro a ha
  have hm := nc_degree (show n≤10 by dsimp only [n];omega) ha
  dsimp only [f,g,Prod.swap,Prod.fst,Prod.snd]
  have q : a.2+a.1≤10 := by dsimp [n] at hm;omega
  have t : (j+a.2)+(k+a.1)≤10 := by dsimp [n] at hm;omega
  rw [(pairs_sym h q hc hu).1,phase_sym h t,reflect_times]

theorem half_moments {w : Witness} (h : ∀ d, d<11 → mirrors w d=true)
    (hm : ∀ c, c<2 → ∀ d, d<10 → bandM w c d=true) :
    ∀ c, c<4 → ∀ d, d<10 → bandM w c d=true := by
  intro c hc d hd
  by_cases hz : c<2
  · exact hm c hz d hd
  apply List.all_eq_true.mpr
  intro j hj
  have hle := List.mem_range.mp hj
  let k := d-j
  have H : j+k=d := by dsimp only [k];omega
  have hs := (pairs_sym h (j:=j) (k:=k) (c:=c) (by omega) (by omega) hc).2 (by omega)
  have hh : bandM w (3-c) (k+j)=true := hm _ (by omega) _ (by omega)
  have h' := eqz.mp (band_at (j:=k) (k:=j) hh)
  apply eqz.mpr
  exact hs.trans ((congrArg (reflect c) h').trans (wm_swapped h (by omega) (by omega) hc).symm)

theorem all2 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) : ∀ c, c<2 → P c := by
  intro c h
  match c with
  | 0 => exact h0
  | 1 => exact h1
  | _+2 => omega
#print axioms half_moments
end Bohr135.Axis.Raw.Difference
