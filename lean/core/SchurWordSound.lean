import SchurWholeArithmetic
import SchurWholeAlgebra
import WholeShape
open Finset Matrix BidiscBohr.Certificate.KernelMatrix
noncomputable section
namespace BidiscBohr.SchurCert.Whole

def y : ℕ := 2^width
def x : ℕ := 2^gap
def mat (a : Word) : A (n:=n) := fun i j => (ndigit y (lowRow a i) j:ℤ)-a.offset

theorem bits_eq (k : ℕ) : bits k=2^k := by simp [bits,Nat.shiftLeft_eq]
theorem x_eq : x=y^(n+1) := by simp only [x,y,gap,pow_mul]
theorem y_pos : 0<y := pow_pos (by decide) _
theorem xy_le : y^n≤x := by rw [x_eq,pow_succ]; exact Nat.le_mul_of_pos_right _ y_pos
theorem y_le_x : y≤x := by rw [x_eq]; exact Nat.le_self_pow (by decide) _
theorem lowRep : ((geoLow:ℕ):ℤ)=geo y n := by
  change ((repunit2 width n:ℕ):ℤ)=_
  rw [repunit2_spec (by decide), natGeo_int]
  rfl
theorem highRep : ((geoHigh:ℕ):ℤ)=geo x n := by
  change ((repunit2 gap n:ℕ):ℤ)=_
  rw [repunit2_spec (by decide),natGeo_int]
  rfl
theorem lowMask (a : ℕ) : a*geoLow=repeatedDigit y a n := by
  change a*repunit2 width n=_
  rw [repunit2_spec (by decide),repeatedDigit_eq_geo]
  rfl
theorem highMask (a : ℕ) : a*geoHigh=repeatedDigit x a n := by
  change a*repunit2 gap n=_
  rw [repunit2_spec (by decide),repeatedDigit_eq_geo]
  rfl
structure WordSpec (a : Word) : Prop where
  positive : 0<a.offset
  bound : bounded (mat a) a.offset
  unsigned : ∀ i j, -(a.offset:ℤ) ≤ mat a i j
  asGrid : gridEval x y (mat a)=eval a
  asRow : ∀ i : Fin n, axisEval y ((mat a) i)=row a i
  asCol : ∀ k : Fin n, axisEval x (fun i => mat a i k)=col a k
  lowCol : ∀ k : Fin n, axisEval y (fun i => mat a i k)=Whole.lowCol a k

theorem word_sound (a : Word) (H : wordOK a=true) : WordSpec a := by
  simp only [wordOK,Bool.and_eq_true,decide_eq_true_eq,allUpTo_spec] at H
  obtain ⟨⟨⟨⟨ho,hao,hsize⟩,gr⟩,hrowid⟩,hj⟩ := H
  have hxy : bits (gap*n)=x^n := by rw [bits_eq,x,pow_mul]
  have hly : bits (width*n)=y^n := by rw [bits_eq,y,pow_mul]
  rw [hxy] at hsize
  change 2*a.offset<bits width at hao
  rw [bits_eq] at hao
  change 2*a.offset<y at hao
  have hd : 2*a.offset-1<y := by omega
  have hbrow (i : Fin n) := gr i i.isLt
  simp only [hxy,hly,lowMask] at hbrow
  have hrd (i j : Fin n) : ndigit y (lowRow a i) j ≤ 2*a.offset-1 :=
    masked_digit_bound (w:=width) hd j.isLt (hbrow i).2.1
  have bnd (i j : Fin n) : |mat a i j|≤(a.offset:ℤ) := by
    have hz := hrd i j
    change |(ndigit y (lowRow a i) j:ℤ)-(a.offset:ℤ)| ≤ _
    exact abs_le.mpr ⟨by omega,by omega⟩
  have hrow (i : Fin n) : axisEval y ((mat a) i)=row a i := by
    change axisEval y (fun j : Fin n => (ndigit y (lowRow a i) j:ℤ) - a.offset) = _
    rw [axisEval_digits,Nat.mod_eq_of_lt (hbrow i).1]
    simp only [row,lowRep]
  have hgrid : gridEval x y (mat a)=eval a := by
    change (∑ i : Fin n,(x:ℤ)^i.val*axisEval y ((mat a) i))=_
    simp only [hrow]
    simp only [isum_eq_fin,bits_eq,pow_mul,Nat.cast_pow,Nat.cast_ofNat] at hrowid
    simpa only [x,Nat.cast_pow,Nat.cast_ofNat] using hrowid
  let c : A (n:=n) := fun i k => (ndigit x (highCol a k) i:ℤ)-a.offset
  have highGuard (k : Fin n) : highCol a k &&& repeatedDigit x (2*a.offset-1) n=highCol a k := by
    rw [← highMask]
    simp only [highCol,Nat.and_assoc,Nat.and_self]
  have ch (k i : Fin n) : ndigit x (highCol a k) i≤2*a.offset-1 :=
    masked_digit_bound (w:=gap) (hd.trans_le y_le_x) i.isLt (highGuard k)
  have hb (k : Fin n) : highCol a k<x^n :=
    (hbrow k).2.2
  have ceSize (k : Fin n) : highCol a k < (y^(n+1))^n := by rw [← x_eq]; exact hb k
  have ceDigit (k : Fin n) (i : ℕ) (hi : i<n) : ndigit (y^(n+1)) (highCol a k) i+1<y := by
    rw [← x_eq]; have t : ndigit x (highCol a k) i ≤ 2*a.offset-1 := ch k ⟨i,hi⟩; omega
  have CE (k : Fin n) := column_evaluations (n:=n) (by decide) y_pos (highCol a k) (a.offset:ℤ)
    (ceSize k) (ceDigit k)
  simp only [← x_eq] at CE
  have cgrid : gridEval x y c=eval a := by
    rw [grid_cols]
    simp only [c,fun k => (CE k).1]
    simp only [isum_eq_fin,bits_eq,pow_mul,Nat.cast_pow,Nat.cast_ofNat,col,highRep] at hj
    simpa only [y,Nat.cast_pow,Nat.cast_ofNat] using hj
  have hcb : bounded c (a.offset:ℤ) := by
    intro i j; have h := ch j i
    change |(ndigit x (highCol a j) i:ℤ)-(a.offset:ℤ)| ≤ _
    exact abs_le.mpr ⟨by omega,by omega⟩
  have he : mat a=c := eq_of_eval x y (by exact_mod_cast y_pos) (by exact_mod_cast xy_le)
    bnd hcb (by exact_mod_cast (show a.offset+a.offset<y by omega)) (hgrid.trans cgrid.symm)
  refine ⟨ho,bnd,fun i j => (abs_le.mp (bnd i j)).1,hgrid,hrow,?_,?_⟩
  · intro k; rw [he]; simpa only [c,col,highRep] using (CE k).1
  · intro k; rw [he]; simpa only [c,Whole.lowCol,modulus,hly,lowRep] using (CE k).2

#print axioms word_sound
end BidiscBohr.SchurCert.Whole
