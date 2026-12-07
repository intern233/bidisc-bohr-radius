import SchurPacketArithmetic
import PackedPolynomial
import KernelMatrixSound
open Finset BidiscBohr.Certificate.KernelMatrix
noncomputable section
namespace BidiscBohr.SchurCert

def mm (a b : Tbl) (i j : Nat) : Int := ∑ k ∈ Finset.range 66, a i k*b k j
def trn (a : Tbl) (i j : Nat) : Int := a j i
abbrev bounded (A : Tbl) (L : ℤ) : Prop := ∀ i<66, ∀ j<66, |A i j|≤L

private theorem mm_bound {a b : Tbl} {A B : ℤ} (hB : 0≤B) (hA : 0≤A)
    (ha : bounded a A) (hb : bounded b B) : bounded (mm a b) (66*A*B) := by
  intro i hi j hj
  calc
    _ ≤ ∑ k ∈ range 66, |a i k*b k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range 66, A*B := Finset.sum_le_sum (fun k hk => by
      rw [abs_mul]; exact mul_le_mul (ha i hi k (mem_range.mp hk)) (hb k (mem_range.mp hk) j hj) (abs_nonneg _) hA)
    _ = _ := by simp; ring

private theorem pack_add' (f g : Nat → Int) :
    pack radix (fun j => f j+g j) 66 0 = pack radix f 66 0 + pack radix g 66 0 := by
  simp only [pack_eq_sum,Nat.zero_add,mul_add,Finset.sum_add_distrib]

private theorem pack_mul' (a b : Tbl) (i : Nat) :
    pack radix (mm a b i) 66 0 = ∑ k ∈ range 66, a i k*pack radix (b k) 66 0 := by
  simp only [pack_eq_sum,Nat.zero_add,mm,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro j _
  ring

private theorem equal_of_packed (a b : Tbl) (C D : ℤ) (h : C+D<radix)
    (ha : bounded a C) (hb : bounded b D)
    (hp : ∀ i<66, pack radix (a i) 66 0 = pack radix (b i) 66 0) :
    ∀ i<66, ∀ j<66, a i j=b i j := by
  intro i hi j hj
  let f := fun k => a i k-b i k
  have hf (k : Nat) (hk : k<66) : |f (0+k)|<radix := by
    simp only [f,Nat.zero_add]
    calc
      |a i k-b i k| ≤ |a i k|+|b i k| := by simpa [sub_eq_add_neg] using abs_add_le (a i k) (-b i k)
      _ < radix := lt_of_le_of_lt (add_le_add (ha i hi k hk) (hb i hi k hk)) h
  have hz : pack radix f 66 0=0 := by
    have hrow := hp i hi
    simp only [pack_eq_sum,Nat.zero_add] at hrow
    simp only [pack_eq_sum,f,Nat.zero_add,mul_sub,Finset.sum_sub_distrib,hrow,sub_self]
  have z := packed_zero_implies_digits_zero radix (by norm_num [radix]) f 66 0 hf hz j hj
  exact sub_eq_zero.mp (by simpa [f] using z)

structure ModeFacts (d : Nat) (a b c : Tbl) (w : RowPacket) : Prop where
  xp : bounded w.xp (2^229)
  xq : bounded w.xq (2^229)
  cBound : bounded c (2^50)
  rp : bounded w.rp (2^56)
  rq : bounded w.rq (2^56)
  solveP : ∀ i<66, ∀ j<66, mm a w.xp i j=eyeAt i j+w.rp i j
  solveQ : ∀ i<66, ∀ j<66, mm b w.xq i j=eyeAt i j+w.rq i j
  quad : ∀ i<66, ∀ j<66, w.quad i j=
    mm c (mm w.xq (trn c)) i j+mm (trn c) (mm w.xp c) i j
  rounding : ∀ i<66, ∀ j<66, 2*|denApprox d*w.mid i j-numApprox d a b w i j*denMid|≤denApprox d

private theorem natAbs_bound {x : ℤ} (b : ℕ) (h : x.natAbs≤2^b) : |x|≤(2:ℤ)^b := by
  have h' := (Nat.cast_le (α:=ℤ)).mpr h
  simpa only [Int.natCast_natAbs,Nat.cast_pow,Nat.cast_ofNat] using h'

theorem rowPacket_sound (d : Nat) (a b c : Tbl) (w : RowPacket)
    (hc : ∀ i<66,rowPacketCheck d a b c w i=true) : ModeFacts d a b c w := by
  have rows (i : Nat) (hi : i<66) := (Bool.and_eq_true_iff.mp (hc i hi)).1
  have tabs (i : Nat) (hi : i<66) := of_decide_eq_true (Bool.and_eq_true_iff.mp (hc i hi)).2
  have atIJ (i : Nat) (hi : i<66) (j : Nat) (hj : j<66) :=
    of_decide_eq_true ((allUpTo_spec _ _).mp (rows i hi) j hj)
  have hA : bounded a (2^50) := fun i hi j hj => natAbs_bound _ (atIJ i hi j hj).1
  have hB : bounded b (2^50) := fun i hi j hj => natAbs_bound _ (atIJ i hi j hj).2.1
  have hC : bounded c (2^50) := fun i hi j hj => natAbs_bound _ (atIJ i hi j hj).2.2.1
  have xp : bounded w.xp (2^229) := fun i hi j hj => natAbs_bound _ (atIJ i hi j hj).2.2.2.1
  have xq : bounded w.xq (2^229) := fun i hi j hj => natAbs_bound _ (atIJ i hi j hj).2.2.2.2.1
  have rp : bounded w.rp (2^56) := fun i hi j hj => natAbs_bound _ (atIJ i hi j hj).2.2.2.2.2.1
  have rq : bounded w.rq (2^56) := fun i hi j hj => natAbs_bound _ (atIJ i hi j hj).2.2.2.2.2.2.1
  have qu : bounded w.quad (2^345) := fun i hi j hj => natAbs_bound _ (atIJ i hi j hj).2.2.2.2.2.2.2.1
  have hEye : bounded eyeAt (2^232) := by
    intro i _ j _; by_cases e : i=j <;> norm_num [eyeAt,e,denRaw,denInv]
  have sol (A X R : Tbl) (v : Vec) (hA : bounded A (2^50)) (hX : bounded X (2^229))
      (hR : bounded R (2^56)) (hv : ∀ i<66, v i=pack radix (X i) 66 0)
      (hs : ∀ i<66, pack radix (fun j => eyeAt i j+R i j) 66 0=isum (fun j => A i j*v j) 66) :
      ∀ i<66, ∀ j<66, mm A X i j=eyeAt i j+R i j := by
    apply equal_of_packed (mm A X) (fun i j => eyeAt i j+R i j) _ ((2:ℤ)^232+2^56) _
      (mm_bound (by norm_num) (by norm_num) hA hX)
    · exact fun i hi j hj => (abs_add_le _ _).trans (add_le_add (hEye i hi j hj) (hR i hi j hj))
    · intro i hi
      rw [hs i hi,isum_eq_range,pack_mul']
      exact Finset.sum_congr rfl (fun j hj => by rw [hv j (mem_range.mp hj)])
    · decide +kernel
  have hCT : bounded (trn c) (2^50) := fun i hi j hj => hC j hj i hi
  refine ⟨xp,xq,hC,rp,rq,sol a w.xp w.rp w.px hA xp rp (fun i hi => (tabs i hi).1)
    (fun i hi => (tabs i hi).2.2.2.2.2.2.1),sol b w.xq w.rq w.qx hB xq rq
    (fun i hi => (tabs i hi).2.1) (fun i hi => (tabs i hi).2.2.2.2.2.2.2.1),?_,?_⟩
  · let v := mm c (mm w.xq (trn c))
    let u := mm (trn c) (mm w.xp c)
    have hv := mm_bound (by norm_num) (by norm_num) hC (mm_bound (by norm_num) (by norm_num) xq hCT)
    have hu := mm_bound (by norm_num) (by norm_num) hCT (mm_bound (by norm_num) (by norm_num) xp hC)
    apply equal_of_packed w.quad (fun i j => v i j+u i j) _ (2*(66*2^50*(66*2^229*2^50))) _ qu
    · intro i hi j hj
      exact (abs_add_le _ _).trans ((add_le_add (hv i hi j hj) (hu i hi j hj)).trans (by norm_num))
    · intro i hi
      rw [pack_add',(tabs i hi).2.2.2.2.2.2.2.2,isum_eq_range,Finset.sum_add_distrib,pack_mul',pack_mul']
      congr 1
      · apply Finset.sum_congr rfl; intro j hj; congr 1
        rw [(tabs j (mem_range.mp hj)).2.2.2.2.2.1,isum_eq_range,pack_mul']
        exact Finset.sum_congr rfl (fun k hk => by rw [(tabs k (mem_range.mp hk)).2.2.2.1]; rfl)
      · apply Finset.sum_congr rfl; intro j hj; congr 1
        rw [(tabs j (mem_range.mp hj)).2.2.2.2.1,isum_eq_range,pack_mul']
        exact Finset.sum_congr rfl (fun k hk => by rw [(tabs k (mem_range.mp hk)).2.2.1])
    · decide +kernel
  · intro i hi j hj
    have n := (atIJ i hi j hj).2.2.2.2.2.2.2.2
    have z : 0≤denApprox d := by dsimp [denApprox,denInv,denRaw]; positivity
    have n' := (Nat.cast_le (α:=ℤ)).mpr n
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Int.natCast_natAbs,abs_of_nonneg z] using n'

#print axioms rowPacket_sound
end BidiscBohr.SchurCert
