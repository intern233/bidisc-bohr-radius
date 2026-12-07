import WholeTensorAlgebra
open scoped BigOperators ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.KernelMatrix

/-- A single evaluation at two separated integer radices certifies every
matrix entry simultaneously. Both signs are accounted for in the correction. -/
theorem whole_gram_posDef {n : ℕ} (x y s δ A B C : ℤ)
    (a b c : Matrix (Fin n) (Fin n) ℤ)
    (hs : 0<s) (hA : 0≤A) (hB : 0≤B) (hC : 0≤C)
    (hdom : (n:ℤ)*C<δ) (hy : 0<y) (hxy : y^n≤x)
    (hsize : 2*s^2*A+2*(n:ℤ)*B^2+2*δ+2*C<y)
    (ha : ∀ i j, |a i j|≤A) (hb : ∀ i j, |b i j|≤B) (hc : ∀ i j, |c i j|≤C)
    (hh : 2*s^2*gridEval x y a =
      2*(∑ k,axisEval x (fun i => b i k)*axisEval y (fun j => b j k)) +
      2*δ*(∑ i : Fin n,x^i.val*y^i.val) +
      ∑ k : Fin n, (y^k.val*axisEval x (fun i => c i k) +
         x^k.val*axisEval y (fun i => c i k))) :
    (complexify a).PosDef := by
  let g (i j : Fin n) : ℤ := ∑ k, b i k*b j k
  let rhs (i j : Fin n) : ℤ := 2*g i j+2*δ*(if i=j then 1 else 0)+(c i j+c j i)
  let f (i j : Fin n) : ℤ := 2*s^2*a i j-rhs i j
  have hz : gridEval x y f=0 := by
    have hr := gridEval_rhs x y δ b c
    change gridEval x y rhs = _ at hr
    rw [←hr] at hh
    simpa only [f,gridEval,axisEval_sub,axisEval_mul,hh,sub_self] using
      (show 2*s^2*gridEval x y a-gridEval x y rhs=0 from sub_eq_zero.mpr hh)
  have hg (i j : Fin n) : |g i j|≤(n:ℤ)*B^2 := by
    apply le_trans (Finset.abs_sum_le_sum_abs ..)
    have h1 (k : Fin n) : |b i k*b j k|≤B^2 := by
      rw [abs_mul,pow_two]; exact mul_le_mul (hb i k) (hb j k) (abs_nonneg _) hB
    simpa using Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => h1 k)
  have hδ : 0≤δ := (mul_nonneg (by positivity : (0:ℤ)≤n) hC).trans hdom.le
  have hbound (i j : Fin n) : |f i j|<y := by
    apply lt_of_le_of_lt _ hsize
    have ha' : |2*s^2*a i j|≤2*s^2*A := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*s^2)]
      exact mul_le_mul_of_nonneg_left (ha i j) (by positivity)
    have hg' : |2*g i j|≤2*((n:ℤ)*B^2) := by
      rw [abs_mul, abs_of_nonneg (by decide : (0:ℤ)≤2)]
      exact mul_le_mul_of_nonneg_left (hg i j) (by decide)
    have hd : |2*δ*(if i=j then (1:ℤ) else 0)|≤2*δ := by
      split <;> simp [abs_of_nonneg (by positivity : 0≤2*δ)] <;> positivity
    have hh1 := abs_add_le (c i j) (c j i)
    have hr1 := abs_add_le (2*g i j) (2*δ*(if i=j then (1:ℤ) else 0))
    have hr2 := abs_add_le (2*g i j + 2*δ*(if i=j then (1:ℤ) else 0)) (c i j+c j i)
    have hs1 := abs_add_le (2*s^2*a i j) (-rhs i j)
    rw [abs_neg] at hs1
    change |2*s^2*a i j-rhs i j|≤_
    rw [sub_eq_add_neg]
    dsimp only [rhs] at hs1 ⊢
    linear_combination (norm := ring_nf) (exp := 1) hs1 + hr2 + hr1 + hh1 + ha' + hg' + hd + hc i j + hc j i <;> decide
  have he (i j : Fin n) : 2*s^2*a i j = rhs i j :=
    sub_eq_zero.mp (gridEval_injective_zero x y hy hxy f hbound hz i j)
  let M : Matrix (Fin n) (Fin n) ℤ := fun i j => s^2*a i j
  let R := M - b * b.transpose
  have hR (i j : Fin n) : 2*R i j=2*δ*(if i=j then 1 else 0)+(c i j+c j i) := by
    have he' := he i j
    change 2*(s^2*a i j-(∑ k,b i k*b j k))=_
    dsimp [rhs,g] at he'
    linarith only [he']
  have hRs (i j : Fin n) : R j i = R i j := by
    have h := hR i j; have h' := hR j i
    by_cases e : i=j
    · subst j; rfl
    · simp only [if_neg e] at h
      simp only [if_neg (Ne.symm e)] at h'
      linarith
  have hdll (i : Fin n) : δ-C≤R i i := by
    have h := hR i i
    simp at h
    linarith only [h,(abs_le.mp (hc i i)).1]
  have hoff (i j : Fin n) (h : j≠i) : |R i j|≤C := by
    have h' := hR i j
    rw [if_neg (Ne.symm h),mul_zero,zero_add] at h'
    have p := abs_le.mp (hc i j)
    have q := abs_le.mp (hc j i)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hrow (i : Fin n) : ∑ j ∈ Finset.univ.erase i, |R i j| < R i i := by
    have ht := Finset.sum_le_sum (s:=Finset.univ.erase i)
      (fun j hj => hoff i j (Finset.mem_erase.mp hj).1)
    have hn : 0<n := i.pos
    simp only [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
    rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at ht
    linarith only [ht,hdom,hdll i]
  have hM : (complexify M).PosDef := posDef_of_gram_residual hRs hrow
  have hsR : (0:ℝ)<s := by exact_mod_cast hs
  have hsq : (0:ℝ)<(s:ℝ)^2 := sq_pos_of_pos hsR
  have hm : complexify M = (s:ℝ)^2 • complexify a := by
    ext i j
    change ((s^2*a i j:ℤ):ℂ) = (s:ℝ)^2 • ((a i j:ℤ):ℂ)
    simp [Complex.real_smul]
  rw [hm] at hM
  simpa only [smul_smul,inv_mul_cancel₀ hsq.ne',one_smul] using hM.smul (inv_pos.mpr hsq)

end BidiscBohr.Certificate.KernelMatrix
