import WholeExactCheck
import WholeWordDecode
import WholeGramSound
open scoped BigOperators MatrixOrder ComplexOrder
namespace BidiscBohr.Certificate.KernelMatrix

theorem geo_eq_axisEval_one (b : ℤ) (n : ℕ) :
    geo b n= ∑ i : Fin n, b^i.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [geo]
  | succ n ih =>
    rw [geo,Finset.sum_range_succ',ih,Finset.mul_sum]
    simp only [pow_zero,pow_succ']
    ring

theorem wholeExactSound {n w : ℕ} {s δ : ℤ} (a : ℕ) (b c : ℕ → ℕ)
    (A B C : ℕ) (hn : 0<n) (hs : 0<s) (hdom : (n:ℤ)*(C:ℤ)<δ)
    (hsize : 2*s^2*(A:ℤ)+2*(n:ℤ)*(B:ℤ)^2+2*δ+2*(C:ℤ)<(2:ℤ)^w)
    (hA : 0<A) (hB : 0<B) (hC : 0<C)
    (hAg : 2*A<2^w) (hBg : 2*B<2^w) (hCg : 2*C<2^w)
    (hg : wholeGuardCheck n w ((2^w)^n) ((2^(w*(n+1)))^n)
      (repeatedDigit (2^w) (2*A-1) n)
      (repeatedDigit (2^(w*(n+1))) (2*B-1) n)
      (repeatedDigit (2^(w*(n+1))) (2*C-1) n) a b c=true)
    (he : wholeIdentity n w ((2^w)^n-1) s δ A B C (geo ((2:ℤ)^w) n)
      (geo ((2:ℤ)^(w*(n+1))) n) (geo ((2:ℤ)^(w*(n+2))) n) a b c=true) :
    (complexify (wholeTable (2^(w*(n+1))) (2^w) a A n)).PosDef := by
  let y : ℕ := 2^w
  let x : ℕ := 2^(w*(n+1))
  have hy : 0<y := pow_pos (by decide) _
  have hxy : x=y^(n+1) := by dsimp [x,y]; rw [pow_mul]
  have h1 : 1≤y := hy
  have hyx : y ≤ x := by rw [hxy]; exact Nat.le_self_pow (by omega) y
  have hp : y^n ≤ x := by rw [hxy,pow_succ]; exact Nat.le_mul_of_pos_right _ hy
  have hAZ : 0≤(A:ℤ) := by positivity
  have hBZ : 0≤(B:ℤ) := by positivity
  have hCZ : 0≤(C:ℤ) := by positivity
  simp only [wholeGuardCheck,Bool.and_eq_true,decide_eq_true_eq,allUpTo_spec] at hg
  change a<x^n ∧ _ at hg
  have guard (k : ℕ) (hk : k<n) :
      ndigit x a k < y^n ∧
      ndigit x a k &&& repeatedDigit y (2*A-1) n=ndigit x a k ∧
      b k<x^n ∧ b k &&& repeatedDigit x (2*B-1) n=b k ∧
      c k<x^n ∧ c k &&& repeatedDigit x (2*C-1) n=c k := by
    have h := hg.2 k hk
    simpa only [ndigit,Nat.shiftRight_eq_div_pow,pow_mul,x,y] using h
  have absDigit {o z : ℕ} (ho : 0<o) (hz : z≤2*o-1) : |(z:ℤ)-(o:ℤ)|≤(o:ℤ) := by
    exact abs_le.mpr ⟨by omega,by omega⟩
  have bg (k i : Fin n) : ndigit x (b k) i ≤2*B-1 :=
    masked_digit_bound (w:=w*(n+1)) (lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_lt_of_le hBg hyx))
      i.isLt (guard k k.isLt).2.2.2.1
  have cg (k i : Fin n) : ndigit x (c k) i ≤2*C-1 :=
    masked_digit_bound (w:=w*(n+1)) (lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_lt_of_le hCg hyx))
      i.isLt (guard k k.isLt).2.2.2.2.2
  let bm : Matrix (Fin n) (Fin n) ℤ := fun i k => (ndigit x (b k) i:ℤ)-(B:ℤ)
  let cm : Matrix (Fin n) (Fin n) ℤ := fun i k => (ndigit x (c k) i:ℤ)-(C:ℤ)
  have bc (k : Fin n) := column_evaluations hn hy (b k) (B:ℤ)
     (hxy ▸ (guard k k.isLt).2.2.1) (by intro i hi; have h := bg k ⟨i,hi⟩; rw [hxy] at h; dsimp [y] at *; omega)
  have cc (k : Fin n) := column_evaluations hn hy (c k) (C:ℤ)
     (hxy ▸ (guard k k.isLt).2.2.2.2.1) (by intro i hi; have h := cg k ⟨i,hi⟩; rw [hxy] at h; dsimp [y] at *; omega)
  simp only [←hxy] at bc cc
  have haeval := gridEval_wholeTable x y a (A:ℤ) n hg.1 (fun i => (guard i i.isLt).1)
  apply whole_gram_posDef (x:ℤ) (y:ℤ) s δ (A:ℤ) (B:ℤ) (C:ℤ) _ bm cm hs hAZ hBZ hCZ hdom
    (by exact_mod_cast hy) (by exact_mod_cast hp) (by simpa [y] using hsize)
  · intro i j
    exact absDigit hA (masked_digit_bound (w:=w) (lt_of_le_of_lt (Nat.sub_le _ _) hAg)
      j.isLt (guard i i.isLt).2.1)
  · intro i k; exact absDigit hB (bg k i)
  · intro i k; exact absDigit hC (cg k i)
  · have hdiag : (∑ i : Fin n, (x:ℤ)^i.val*(y:ℤ)^i.val)=geo ((2:ℤ)^(w*(n+2))) n := by
      simp only [geo_eq_axisEval_one,←mul_pow]
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      dsimp [x,y]
      push_cast
      rw [← pow_add,show w*(n+1)+w=w*(n+2) by ring]
    rw [haeval,hdiag]
    simp only [bm,cm,fun k => (bc k).1,fun k => (bc k).2,fun k => (cc k).1,fun k => (cc k).2]
    simp only [wholeIdentity,decide_eq_true_eq,isum_eq_fin,Int.ofNat_eq_natCast,Nat.shiftLeft_eq,
      one_mul,Nat.cast_pow,Nat.cast_ofNat,pow_mul] at he
    simpa only [x,y,Nat.cast_pow,Nat.cast_ofNat,pow_mul] using he

#print axioms wholeExactSound
end BidiscBohr.Certificate.KernelMatrix
