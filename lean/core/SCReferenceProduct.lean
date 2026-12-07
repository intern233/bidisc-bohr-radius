import SCReferenceSquare
noncomputable section
namespace BidiscBohr.SC

def xSparse (p : ℕ) (m : ℕ×ℕ) : ℂ :=
  let c := Real.cos referenceAngle
  let s := Real.sin referenceAngle
  if p=0 then
    if m=(1,0) then -1 else if m=(1,1) then ⟨c,-s⟩ else 0
  else if m=(0,1) then -Complex.I else if m=(1,1) then ⟨s,c⟩ else 0

def ySparse (q : ℕ) (m : ℕ×ℕ) : ℂ :=
  let c := Real.cos referenceAngle
  let s := Real.sin referenceAngle
  if q=0 then
    if m=(0,0) then ⟨-c,-s⟩ else if m=(0,1) then 1 else 0
  else if m=(0,0) then ⟨-s,c⟩ else if m=(1,0) then -Complex.I else 0

def xPositions (p : ℕ) : List (ℕ×ℕ) := if p=0 then [(1,0),(1,1)] else [(0,1),(1,1)]
def yPositions (q : ℕ) : List (ℕ×ℕ) := if q=0 then [(0,0),(0,1)] else [(0,0),(1,0)]

theorem x_positions (p : ℕ) : (xa p).map Prod.fst = xPositions p := by cases p <;> rfl
theorem y_positions (q : ℕ) : (yb q).map Prod.fst = yPositions q := by cases q <;> rfl

private theorem one_of_pair {A : Type*} {v a b : A} (hv : v∈[a,b]) : v=a ∨ v=b :=
  (List.mem_cons.mp hv).imp_right List.eq_of_mem_singleton

private theorem x_scale (p : ℕ) (v : NatTerm) (h : v∈xa p) :
    1≤v.1.1+v.1.2 ∧ v.2.val = (D:ℂ)^(v.1.1+v.1.2-1)*xSparse p v.1 := by
  cases p <;> rcases one_of_pair h with rfl|rfl
  all_goals constructor
  any_goals decide
  all_goals apply Complex.ext <;> norm_num [xSparse,Gauss.val,Complex.mul_re,Complex.mul_im] <;>
    linarith only [reference_parameters.1,reference_parameters.2]

private theorem y_scale (q : ℕ) (v : NatTerm) (h : v∈yb q) :
    v.2.val = (D:ℂ)^(v.1.1+v.1.2+1)*ySparse q v.1 := by
  cases q <;> rcases one_of_pair h with rfl|rfl
  all_goals apply Complex.ext <;> norm_num [ySparse,Gauss.val,Complex.mul_re,Complex.mul_im,pow_two] <;>
    linarith only [reference_parameters.1,reference_parameters.2]

private theorem val_fold (l : List Gauss) : (l.foldr Gauss.add Gauss.zero).val=(l.map Gauss.val).sum := by
  induction l with
  | nil => apply Complex.ext <;> simp [Gauss.val,Gauss.zero]
  | cons a l ih =>
    simp only [List.foldr_cons,List.map_cons,List.sum_cons,← ih]
    apply Complex.ext <;> simp [Gauss.val,Gauss.add]

private theorem val_scale_mul (n : ℤ) (a b : Gauss) :
    ((a.mul b).scale n).val = (n:ℂ)*(a.val*b.val) := by
  apply Complex.ext <;> simp [Gauss.val,Gauss.mul,Gauss.scale,Complex.mul_re,Complex.mul_im,add_comm]

def squareLag (j k a b : ℕ) : ℂ :=
  if a≤j ∧ b≤k then (referenceSquare (j-a) (k-b):ℂ) else 0

def referenceProduct (j k p q : ℕ) : ℂ :=
  (1/2:ℂ)*(((xPositions p).flatMap (fun x => (yPositions q).map (fun y =>
    xSparse p x*ySparse q y*squareLag j k (x.1+y.1) (x.2+y.2)))).sum)

private theorem product_term (j k p q : ℕ) (hn : j+k≤12) (x y : NatTerm) (hx : x∈xa p) (hy : y∈yb q) :
    (((x.2.mul y.2).scale (D^(12-j-k)*lag squareBasis j k (x.1.1+y.1.1) (x.1.2+y.1.2))).val) =
    (D:ℂ)^12*(xSparse p x.1*ySparse q y.1*squareLag j k (x.1.1+y.1.1) (x.1.2+y.1.2)) := by
  obtain ⟨hx₀,hx'⟩ := x_scale p x hx
  have hy' := y_scale q y hy
  rw [val_scale_mul,Int.cast_mul,Int.cast_pow,hx',hy',lag,squareLag]
  split_ifs with h
  · let a := j-(x.1.1+y.1.1)
    let b := k-(x.1.2+y.1.2)
    have hdeg : a+b≤12 := by dsimp [a,b]; omega
    have hs : (squareBasis a b:ℂ)=(D:ℂ)^(a+b)*(referenceSquare a b:ℂ) := by
      exact_mod_cast squareBasis_reference a b hdeg
    have ee : (12-j-k)+(a+b)+(x.1.1+x.1.2-1)+(y.1.1+y.1.2+1)=12 := by dsimp [a,b]; omega
    have hp : (D:ℂ)^(12-j-k)*(D:ℂ)^(a+b)*(D:ℂ)^(x.1.1+x.1.2-1)*(D:ℂ)^(y.1.1+y.1.2+1)=(D:ℂ)^12 := by
      rw [← pow_add,← pow_add,← pow_add,ee]
    change (D:ℂ)^(12-j-k)*(squareBasis a b:ℂ)*_=_
    rw [hs,← hp]
    ring
  · simp

private theorem flat_double {A B E F : Type*} (xs : List A) (ys : List B) (px : A → E) (py : B → F)
    (g : A → B → ℂ) (f : E → F → ℂ) (d : ℂ)
    (H : ∀ x∈xs, ∀ y∈ys, g x y=d*f (px x) (py y)) :
    (xs.flatMap (fun x => ys.map (g x))).sum=
      d*(((xs.map px).flatMap (fun x => (ys.map py).map (f x))).sum) := by
  simp only [flatMap_sum,List.map_map,Function.comp_def]
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum; apply List.map_congr_left
  intro x hx
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum; apply List.map_congr_left
  intro y hy; exact H x hx y hy

theorem calcProduct_reference (j k p q : ℕ) (hn : j+k≤12) :
    (calcProduct j k p q).val/(Q:ℂ)=referenceProduct j k p q := by
  have eq : (calcProduct j k p q).val = (D:ℂ)^12*
      (((xPositions p).flatMap (fun x => (yPositions q).map (fun y =>
        xSparse p x*ySparse q y*squareLag j k (x.1+y.1) (x.2+y.2)))).sum) := by
    rw [calcProduct,val_fold,List.map_flatMap]
    simp only [List.map_map,Function.comp_def]
    rw [← x_positions,← y_positions]
    apply flat_double (xa p) (yb q) Prod.fst Prod.fst _ _ _
    exact fun x hx y hy => product_term j k p q hn x y hx hy
  rw [eq,referenceProduct]
  have hd : (D:ℂ)≠0 := by norm_num [D]
  simp only [Q,Int.cast_mul,Int.cast_ofNat,Int.cast_pow]
  field_simp
  <;> ring

theorem product_reference (j k p q : ℕ) (hn : j+k≤12) (hp : p<2) (hq : q<2) :
    (product j k p q).val/(Q:ℂ)=referenceProduct j k p q := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := checkedProduct j k hn
  interval_cases p <;> interval_cases q
  · rw [h₁]; exact calcProduct_reference _ _ _ _ hn
  · rw [h₂]; exact calcProduct_reference _ _ _ _ hn
  · rw [h₃]; exact calcProduct_reference _ _ _ _ hn
  · rw [h₄]; exact calcProduct_reference _ _ _ _ hn

#print axioms calcProduct_reference
#print axioms product_reference
end BidiscBohr.SC
