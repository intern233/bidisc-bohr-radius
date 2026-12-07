import AnchorFast
namespace BidiscBohr.Anchor

def stepPass (p : Params) (n j : ℕ) (u v w z : Cell) : Bool :=
  let qx := p.a*(v.x+w.x)-p.e*z.x + (if n=1 then p.scale*p.a else 0) -
    (if j=1 ∧ n-j=1 then 2*p.e*p.scale else 0)
  let qy := p.a*(v.y+w.y)-p.e*z.y + (if n=1 then p.scale*p.b else 0)
  decide (|p.d*u.x-qx| ≤ p.d ∧ |p.d*u.y-qy| ≤ p.d ∧
    (u.m:ℤ)^2 ≤ u.x^2+u.y^2 ∧ u.x^2+u.y^2 < ((u.m:ℤ)+1)^2)

def runPass (p : Params) (n : ℕ) : ℕ → List Cell → List Cell → List Cell → List Cell → Bool
  | _, [], _, _, _ => true
  | j, u::us, vs, ws, zs =>
    stepPass p n j u (vs.headD default) (ws.headD default) (zs.headD default) &&
      runPass p n (j+1) us vs.tail ws.tail zs.tail

private theorem tail_access (s : List Cell) (i : ℕ) : s.tail[i]? = s[i+1]? := by
  cases s <;> rfl

private theorem head_access (s : List Cell) : s.headD default = s[0]?.getD default := by cases s <;> rfl

theorem runPass_at (p : Params) (n : ℕ) (j : ℕ) (u v w z : List Cell) (i : ℕ)
    (h : runPass p n j u v w z=true) (hi : i<u.length) :
    stepPass p n (j+i) (u[i]?.getD default) (v[i]?.getD default)
      (w[i]?.getD default) (z[i]?.getD default)=true := by
  induction i generalizing j u v w z with
  | zero =>
    cases u with
    | nil => simp at hi
    | cons x xs =>
      have hh := (Bool.and_eq_true_iff.mp h).1
      simpa [head_access,List.head?_eq_getElem?] using hh
  | succ i ih =>
    cases u with
    | nil => simp at hi
    | cons x xs =>
      have h' := (Bool.and_eq_true_iff.mp h).2
      have H := ih (j+1) xs v.tail w.tail z.tail h' (by simpa using hi)
      simpa only [tail_access,List.getElem?_cons_succ,show j+1+i=j+(i+1) by omega] using H

def streamOK (p : Params) (n : ℕ) (cur prv bak : Array Cell) : Bool :=
  runPass p n 0 cur.toList (default::prv.toList) prv.toList (default::bak.toList)

theorem directOK_of_stream (p : Params) (n : ℕ) (cur prv bak : Array Cell)
    (hn : 2≤n) (hc : cur.size=n+1) (hp : prv.size=n) (hb : bak.size=n-1)
    (h : streamOK p n cur prv bak=true) : directOK p n cur prv bak=true := by
  rw [directOK,List.all_eq_true]
  intro j hj
  have hmem := List.mem_range.mp hj
  have H := runPass_at p n 0 cur.toList (default::prv.toList) prv.toList (default::bak.toList)
    j h (by simpa [hc] using hmem)
  cases j with
  | zero =>
    have hnon : n≠0 := by omega
    simpa [directCell,stepPass,hnon] using H
  | succ j =>
    by_cases hj0 : n-(j+1)=0
    · have hj : j+1=n := by omega
      have hpnone : prv[j+1]?=none := Array.getElem?_eq_none_iff.mpr (by omega)
      have hbnone : bak[j]?=none := Array.getElem?_eq_none_iff.mpr (by omega)
      simpa [directCell,stepPass,hj0,hpnone,hbnone] using H
    · simpa [directCell,stepPass,hj0] using H

def streamSum (a : Array Cell) : ℕ := (a.toList.map Cell.m).sum

theorem directSum_eq_stream (a : Array Cell) : directSum a = streamSum a := by
  unfold directSum streamSum
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    have hi : i<a.size := by simpa using h₁
    simp [hi]

end BidiscBohr.Anchor
