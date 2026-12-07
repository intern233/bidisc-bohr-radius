import TorusAxis
import TensorCheck

namespace BidiscBohr.TorusCertificate
open Bohr135.Sector BidiscBohr.Bernstein
open scoped BigOperators ComplexConjugate

structure Mode where
  j : ℕ
  k : ℕ
  neg : Bool
  c : ℤ
  s : ℤ

def quarter (m : Mode) (a b : ℕ) : ℕ :=
  (m.j*a + (if m.neg then 3 else 1)*m.k*b)%4

def rotate (c s : ℤ) : ℕ → ℤ × ℤ
  | 0 => (c,s)
  | 1 => (s,-c)
  | 2 => (-c,-s)
  | _ => (-s,c)

def Mode.atoms (m : Mode) (a b : ℕ) : List Atom :=
  let p := rotate m.c m.s (quarter m a b)
  let e : ℤ := if m.neg then -1 else 1
  [⟨2*m.j,2*m.k,p.1⟩,⟨2*m.j+1,2*m.k+1,-e*p.1⟩,
   ⟨2*m.j+1,2*m.k,p.2⟩,⟨2*m.j,2*m.k+1,e*p.2⟩]

def channel (P : Axis) (s i : ℕ) : ℤ :=
  if s%2=0 then P.re (s/2) i else P.im (s/2) i

def realCombine (T : List Atom) (X Y : ℕ → ℝ) : ℝ :=
  (T.map fun t => (t.c:ℝ)*X t.x*Y t.y).sum

private theorem rc_cons (t : Atom) (T : List Atom) (X Y : ℕ → ℝ) :
    realCombine (t::T) X Y = (t.c:ℝ)*X t.x*Y t.y + realCombine T X Y := rfl

theorem combine_real (T : List Atom) (X Y : ℕ → ℤ) :
    (combine T X Y : ℝ) = realCombine T (fun s => (X s:ℝ)) (fun s => (Y s:ℝ)) := by
  induction T with
  | nil => simp [combine,realCombine]
  | cons t ts ih => simp only [combine,List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul,
      rc_cons] at *; rw [ih]

noncomputable def axisValue (P : Axis) (s : ℕ) (u v : ℝ) :=
  evalInt 24 (channel P s) u v

private theorem one_sum (X : ℕ → ℤ) (u v a : ℝ) :
    (∑ i ∈ Finset.range 25, ((X i:ℝ)*a)*u^(24-i)*v^i) = evalInt 24 X u v * a := by
  unfold evalInt evalH
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem tensor_eval (T : List Atom) (X Y : Axis) (u v x y : ℝ) :
    (∑ i ∈ Finset.range 25, ∑ j ∈ Finset.range 25,
      (combine T (fun s => channel X s i) (fun s => channel Y s j):ℝ)*
      (u^(24-i)*v^i)*(x^(24-j)*y^j)) =
      realCombine T (fun s => axisValue X s u v) (fun s => axisValue Y s x y) := by
  induction T with
  | nil => simp [combine,realCombine]
  | cons t ts ih =>
    have hh (i j : ℕ) : (combine (t::ts) (fun s => channel X s i) (fun s => channel Y s j):ℝ) =
        (t.c:ℝ)*(channel X t.x i:ℝ)*(channel Y t.y j:ℝ)+
        (combine ts (fun s => channel X s i) (fun s => channel Y s j):ℝ) := by
      change ((t.c*channel X t.x i*channel Y t.y j+_:ℤ):ℝ)=_; push_cast; rfl
    simp only [hh,add_mul,Finset.sum_add_distrib,rc_cons,ih]
    congr 1
    have row (i : ℕ) :
      (∑ j ∈ Finset.range 25, (t.c:ℝ)*(channel X t.x i:ℝ)*(channel Y t.y j:ℝ)*
        (u^(24-i)*v^i)*(x^(24-j)*y^j)) =
        (t.c:ℝ)*(channel X t.x i:ℝ)*(u^(24-i)*v^i)*axisValue Y t.y x y := by
      unfold axisValue evalInt evalH
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    simp only [row]
    rw [← Finset.sum_mul]
    congr 1
    unfold axisValue evalInt evalH
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring

theorem realCombine_append (T S : List Atom) (X Y : ℕ → ℝ) :
    realCombine (T++S) X Y = realCombine T X Y + realCombine S X Y := by
  simp [realCombine]

noncomputable def expression (m : Mode) (z w : ℂ) : ℝ :=
  let p := z^m.j * (if m.neg then conj (w^m.k) else w^m.k)
  (m.c:ℝ)*p.re + (m.s:ℝ)*p.im

theorem ev2 (P : Axis) (j : ℕ) (u v : ℝ) :
    axisValue P (2*j) u v = (axisEval P j u v).re ∧
    axisValue P (2*j+1) u v = (axisEval P j u v).im := by
  have h0 : 2*j%2=0 := by omega
  have h1 : (2*j+1)%2 ≠ 0 := by omega
  have d0 : 2*j/2=j := by omega
  have d1 : (2*j+1)/2=j := by omega
  have ha : channel P (2*j) = P.re j := by funext i; simp [channel,h0,d0]
  have hb : channel P (2*j+1) = P.im j := by funext i; simp [channel,h1,d1]
  simp [axisValue,ha,hb,axisEval]

end BidiscBohr.TorusCertificate
