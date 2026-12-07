import AnchorReplay
namespace BidiscBohr.Anchor
def directCell (p : Params) (n j : ℕ) (cur prev back : Array Cell) : Bool := Id.run do
  let k := n-j
  let v := if j=0 then default else prev[j-1]?.getD default
  let w := if k=0 then default else prev[j]?.getD default
  let z := if j=0 ∨ k=0 then default else back[j-1]?.getD default
  let u := cur[j]?.getD default
  let qx := p.a*(v.x+w.x)-p.e*z.x + (if n=1 then p.scale*p.a else 0) -
    (if j=1 ∧ k=1 then 2*p.e*p.scale else 0)
  let qy := p.a*(v.y+w.y)-p.e*z.y + (if n=1 then p.scale*p.b else 0)
  return decide (|p.d*u.x-qx| ≤ p.d ∧ |p.d*u.y-qy| ≤ p.d ∧
    (u.m:ℤ)^2 ≤ u.x^2+u.y^2 ∧ u.x^2+u.y^2 < ((u.m:ℤ)+1)^2)

def directOK (p : Params) (n : ℕ) (cur prev back : Array Cell) : Bool :=
  (List.range (n+1)).all fun j => directCell p n j cur prev back
def getRow (s : Array (Array Cell)) (n : ℕ) : Array Cell := s[n]?.getD #[]
def directSum (a : Array Cell) : ℕ := ((List.range a.size).map fun j => (a[j]?.getD default).m).sum

theorem rowOK_of_direct (p : Params) (s : Array (Array Cell)) (n : ℕ)
    (h : directOK p n (getRow s n) (getRow s (n-1)) (getRow s (n-2))=true) : rowOK p s n=true := by
  rw [directOK,List.all_eq_true] at h
  rw [rowOK,List.all_eq_true]
  intro j hj
  have hmem := List.mem_range.mp hj
  have hN : j+(n-j)=n := by omega
  have hl (h : j≠0) : j-1+(n-j)=n-1 := by omega
  have hd (h : n-j≠0) : j+(n-j-1)=n-1 := by omega
  have hg (h : j≠0) (u : n-j≠0) : j-1+(n-j-1)=n-2 := by omega
  have V : (if j=0 then default else cell s (j-1) (n-j)) =
      (if j=0 then default else (getRow s (n-1))[j-1]?.getD default) := by
    by_cases h0 : j=0
    · rw [if_pos h0,if_pos h0]
    · simp only [if_neg h0,cell,getRow,hl h0]
  have W : (if n-j=0 then default else cell s j (n-j-1)) =
      (if n-j=0 then default else (getRow s (n-1))[j]?.getD default) := by
    by_cases h0 : n-j=0
    · rw [if_pos h0,if_pos h0]
    · simp only [if_neg h0,cell,getRow,hd h0]
  have Z : (if j=0 ∨ n-j=0 then default else cell s (j-1) (n-j-1)) =
      (if j=0 ∨ n-j=0 then default else (getRow s (n-2))[j-1]?.getD default) := by
    by_cases h0 : j=0 ∨ n-j=0
    · rw [if_pos h0,if_pos h0]
    · simp only [if_neg h0,cell,getRow,hg (fun h => h0 (Or.inl h)) (fun h => h0 (Or.inr h))]
  have U : cell s j (n-j) = (getRow s n)[j]?.getD default := by simp only [cell,getRow,hN]
  simpa only [testCell,directCell,V,W,Z,U,hN] using h j hj

theorem rowSum_eq_direct (s : Array (Array Cell)) (n : ℕ) (h : (getRow s n).size=n+1) :
    rowSum s n=directSum (getRow s n) := by
  rw [rowSum,directSum,h]
  congr 1
  apply List.map_congr_left
  intro j hj
  have he : j+(n-j)=n := by have := List.mem_range.mp hj; omega
  simp [cell,getRow,he]

end BidiscBohr.Anchor
