import OuterTransfer

/-! The finite rectangular Cauchy product of two actual bidisc germs. -/
open Matrix Finset Optim.BohrRadius Bidisc.CoeffGram WithLp
open scoped Matrix.Norms.L2Operator InnerProductSpace
namespace BidiscBohr.SupportLayers
noncomputable section

abbrev Bidegree := ℕ × ℕ
private abbrev Splits (n : Bidegree) := Fin (n.1+1) × Fin (n.2+1)
private theorem split_heq {p q : Bidegree} (u : Splits p) (v : Splits q) (h : p=q)
    (h₁ : (u.1:ℕ)=v.1) (h₂ : (u.2:ℕ)=v.2) : HEq u v := by
  subst q; exact heq_of_eq (Prod.ext (Fin.ext h₁) (Fin.ext h₂))

private def regroup : (Σ n : Bidegree, Splits n) ≃ Bidegree × Bidegree where
  toFun q := ((q.2.1,q.2.2),(q.1.1-q.2.1,q.1.2-q.2.2))
  invFun q := ⟨(q.1.1+q.2.1,q.1.2+q.2.2),
    ⟨q.1.1, by omega⟩,⟨q.1.2,by omega⟩⟩
  left_inv := by
    rintro ⟨⟨j,k⟩,⟨m,hm⟩,⟨n,hn⟩⟩
    have e : (m+(j-m),n+(k-n))=(j,k) := Prod.ext
      (Nat.add_sub_of_le (Nat.le_of_lt_succ hm)) (Nat.add_sub_of_le (Nat.le_of_lt_succ hn))
    exact Sigma.ext e (split_heq _ _ e rfl rfl)
  right_inv := by rintro ⟨⟨j,k⟩,⟨m,n⟩⟩; simp

def scalarConv (a b : ℕ → ℕ → ℂ) (j k : ℕ) : ℂ :=
  ∑ m ∈ range (j+1), ∑ n ∈ range (k+1), a m n * b (j-m) (k-n)

theorem germ_mul {f g : ℂ × ℂ → ℂ} {a b : ℕ → ℕ → ℂ}
    (ha : HasBidiscCoefficients f a) (hb : HasBidiscCoefficients g b) :
    HasBidiscCoefficients (fun p => f p*g p) (scalarConv a b) := by
  obtain ⟨r,hr,hr1,hs⟩ := ha
  obtain ⟨t,ht,_,hs'⟩ := hb
  refine ⟨min r t, lt_min hr ht, (min_le_left _ _).trans hr1, ?_⟩
  intro z w hz hw
  let A (p : Bidegree) := a p.1 p.2*z^p.1*w^p.2
  let B (p : Bidegree) := b p.1 p.2*z^p.1*w^p.2
  have ha' : HasSum A (f (z,w)) := hs z w (lt_min_iff.mp hz).1 (lt_min_iff.mp hw).1
  have hb' : HasSum B (g (z,w)) := hs' z w (lt_min_iff.mp hz).2 (lt_min_iff.mp hw).2
  let M (q : Bidegree × Bidegree) := A q.1 * B q.2
  have hm : HasSum M (f (z,w)*g (z,w)) := ha'.mul hb'
    (summable_mul_of_summable_norm ha'.summable.norm hb'.summable.norm)
  have hg := regroup.hasSum_iff.mpr hm
  apply hg.sigma
  intro p
  convert! (hasSum_fintype (fun s : Splits p => M (regroup ⟨p,s⟩))) using 1
  symm
  rw [Fintype.sum_prod_type]
  change (∑ m : Fin (p.1+1), ∑ n : Fin (p.2+1), A (m,n)*B (p.1-m,p.2-n)) = _
  rw [scalarConv,Finset.sum_mul,Finset.sum_mul,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro m _
  rw [Finset.sum_mul,Finset.sum_mul,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro n _
  dsimp only [A,B]
  have em : (m:ℕ)+(p.1-m) = p.1 := Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt)
  have en : (n:ℕ)+(p.2-n) = p.2 := Nat.add_sub_of_le (Nat.le_of_lt_succ n.isLt)
  calc
    _ = (a m n*b (p.1-m) (p.2-n))*(z^(m:ℕ)*z^(p.1-m))*(w^(n:ℕ)*w^(p.2-n)) := by ring
    _ = _ := by rw [←pow_add,←pow_add,em,en]

/-- Index (i,j) of the analytic matrix F contracts against the same stored
index (i,j) of A_i B_j with the transpose convention. -/
theorem product_eq_entries (U : Mat) (v : State) (F : ℂ × ℂ → Mat) (p : ℂ × ℂ) :
    bidiscProduct U v F p = 2*∑ i, ∑ j, F p i j * outerProduct U v p i j := by
  unfold bidiscProduct outerProduct
  dsimp only
  apply congrArg ((2:ℂ)*·)
  let Z := coordinates p
  let R := Ring.inverse (1-Z*U)
  let A := R*Z
  let B := U*R
  change inner ℂ v (Matrix.toEuclideanCLM (n:=Fin 2) (𝕜:=ℂ) (A*(F p*B)) v) = _
  rw [EuclideanSpace.inner_eq_star_dotProduct,ofLp_toEuclideanCLM,dotProduct_comm,
    ←mulVec_mulVec (ofLp v) A (F p * B), ←mulVec_mulVec (ofLp v) (F p) B,
    dotProduct_mulVec (star (ofLp v)) A]
  change (∑ i, (star (ofLp v) ᵥ* A) i * ∑ j, F p i j * (B *ᵥ ofLp v) j) =
    ∑ i, ∑ j, F p i j *((star (ofLp v) ᵥ* A) i * (B *ᵥ ofLp v) j)
  simp_rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Actual coefficients of the scalar model difference formed from the true
matrix and outer-product germs. The coefficient of F is the first factor. -/
theorem actual_convolution (U : Mat) (v : State) {F : ℂ × ℂ → Mat}
    {a : ℕ → ℕ → Mat} (ha : HasOuterCoefficients U v a)
    {f : Fin 2 → Fin 2 → ℕ → ℕ → ℂ}
    (hf : ∀ i j, HasBidiscCoefficients (fun p => F p i j) (f i j)) :
    HasBidiscCoefficients (bidiscProduct U v F)
      (fun j k => 2*∑ i, ∑ l, scalarConv (f i l) (fun x y => a x y i l) j k) := by
  have h (i l : Fin 2) := germ_mul (hf i l) (ha i l)
  have hsum := germ_scale (germ_add (germ_add (h 0 0) (h 0 1)) (germ_add (h 1 0) (h 1 1))) 2
  simp only [Fin.sum_univ_two]
  apply germ_congr hsum
  intro p _
  rw [product_eq_entries]
  simp only [Fin.sum_univ_two]

#print axioms germ_mul
#print axioms actual_convolution
end
end BidiscBohr.SupportLayers
