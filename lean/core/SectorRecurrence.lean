import SectorControl
import CoefficientDomination

/-! Evaluation of the exact Bernstein certificate at an arbitrary point of
its parameter interval. The normalized recurrence determines actual Taylor
coefficients of the symmetric rational model, including the two axes. -/
namespace Bohr135.Sector
open BidiscBohr BidiscBohr.Bernstein Finset
noncomputable section

def evalInt (n : ℕ) (p : Pol) (u v : ℝ) : ℝ :=
  evalH n (fun j => (p j : ℝ)) u v

private theorem eval_congr (n : ℕ) {p r : Pol} {u v : ℝ}
    (h : ∀ i : Fin (n+1), p i = r i) :
    evalInt n p u v = evalInt n r u v := by
  unfold evalInt evalH
  apply sum_congr rfl
  intro i hi
  have h' : p i = r i := h ⟨i,mem_range.mp hi⟩
  dsimp only
  rw [h']

private theorem eval_zero (n : ℕ) (u v : ℝ) : evalInt n (fun _ => 0) u v = 0 := by
  simp [evalInt,evalH]

theorem eval_recurrence {a b j k : ℕ} {P : Packet} (hr : recurrence a b P j k) (u v : ℝ) :
    evalInt 2 (D a b) u v * (evalInt 40 (P.inv j k) u v + evalInt 40 (cross P.inv j k) u v) =
      evalInt 2 (C a b) u v * evalInt 40 (adjacent P.inv j k) u v ∧
    evalInt 2 (D a b) u v * evalInt 40 (P.imag j k) u v =
      evalInt 2 (S a b) u v * evalInt 40 (adjacent P.inv j k) u v := by
  have hr₁ := eval_congr 42 (p:=fun i => conv 2 40 (D a b) (P.inv j k) i + conv 2 40 (D a b) (cross P.inv j k) i) (r:=conv 2 40 (C a b) (adjacent P.inv j k)) (u:=u) (v:=v) fun i => (hr i).1
  have hr₂ := eval_congr 42 (p:=conv 2 40 (D a b) (P.imag j k)) (r:=conv 2 40 (S a b) (adjacent P.inv j k)) (u:=u) (v:=v) fun i => (hr i).2
  unfold evalInt at *
  have cv (f g : Pol) : evalH 42 (fun h => ((conv 2 40 f g h : ℤ) : ℝ)) u v =
      evalH 2 (fun h => (f h : ℝ)) u v * evalH 40 (fun h => (g h : ℝ)) u v :=
    evalH_int_conv 2 40 f g u v
  simp only [evalH_int_add, cv] at hr₁ hr₂
  exact ⟨by simpa only [mul_add] using hr₁, hr₂⟩

theorem eval_den (a b : ℕ) {u v : ℝ} (huv : u+v=1) :
    evalInt 2 (D a b) u v = (q:ℝ)^2 + ((a:ℝ)*u+(b:ℝ)*v)^2 := by
  simp [evalInt,evalH,Finset.sum_range_succ,D,triple,q]
  linear_combination 1024*(u+v+1)*huv

theorem eval_cos (a b : ℕ) {u v : ℝ} (huv : u+v=1) :
    evalInt 2 (C a b) u v = (q:ℝ)^2 - ((a:ℝ)*u+(b:ℝ)*v)^2 := by
  simp [evalInt,evalH,Finset.sum_range_succ,C,triple,q]
  linear_combination 1024*(u+v+1)*huv

theorem eval_sin (a b : ℕ) {u v : ℝ} (huv : u+v=1) :
    evalInt 2 (S a b) u v = 2*(q:ℝ)*((a:ℝ)*u+(b:ℝ)*v) := by
  simp [evalInt,evalH,Finset.sum_range_succ,S,triple,q]
  linear_combination 64*((a:ℝ)*u+(b:ℝ)*v)*huv

theorem eval_den_pos (a b : ℕ) {u v : ℝ} (huv : u+v=1) : 0 < evalInt 2 (D a b) u v := by
  rw [eval_den _ _ huv]
  exact add_pos_of_pos_of_nonneg (by norm_num [q]) (sq_nonneg _)

theorem eval_base (P : Packet) (u v : ℝ) :
    evalInt 40 (P.inv 0 0) u v = baseEval P u v := by
  unfold evalInt evalH baseEval beta denominator
  apply sum_congr rfl
  intro i _
  ring

theorem eval_cross (F : Family) (j k : ℕ) (u v : ℝ) :
    evalInt 40 (cross F j k) u v =
      if j=0 ∨ k=0 then 0 else evalInt 40 (F (j-1) (k-1)) u v := by
  unfold cross
  split <;> simp [eval_zero]

theorem eval_adjacent (F : Family) (j k : ℕ) (u v : ℝ) :
    evalInt 40 (adjacent F j k) u v =
      (if j=0 then 0 else evalInt 40 (F (j-1) k) u v) +
      (if k=0 then 0 else evalInt 40 (F j (k-1)) u v) := by
  by_cases hj : j=0 <;> by_cases hk : k=0 <;>
    simp [adjacent,hj,hk,evalInt,evalH, add_mul, sum_add_distrib]

theorem eval_inv {a b : ℕ} {P : Packet} (hp : Verified a b P) {u v : ℝ}
    (huv : u+v=1) (j k : ℕ) (hn : j+k≤20) :
    evalInt 40 (P.inv j k) u v = baseEval P u v *
      reciprocalCoeff (evalInt 2 (C a b) u v / evalInt 2 (D a b) u v) j k := by
  let d := evalInt 2 (D a b) u v
  let c := evalInt 2 (C a b) u v / d
  have hd : d ≠ 0 := (eval_den_pos a b huv).ne'
  have hc : c*d=evalInt 2 (C a b) u v := div_mul_cancel₀ _ hd
  have step (j k : ℕ) (hn : j+k≤20) (hnz : j+k≠0) :
      evalInt 40 (P.inv j k) u v =
        c*((if j=0 then 0 else evalInt 40 (P.inv (j-1) k) u v) +
          (if k=0 then 0 else evalInt 40 (P.inv j (k-1)) u v)) -
          (if j=0 ∨ k=0 then 0 else evalInt 40 (P.inv (j-1) (k-1)) u v) := by
    have h := hp.recur ⟨j+k,by omega⟩ ⟨j,by change j < j+k+1; omega⟩ hnz
    change recurrence a b P j (j+k-j) at h
    rw [Nat.add_sub_cancel_left] at h
    have eqn := (eval_recurrence h u v).1
    rw [eval_cross,eval_adjacent,← hc] at eqn
    apply mul_left_cancel₀ hd
    linear_combination eqn
  change _ = _ * reciprocalCoeff c j k
  induction j generalizing k with
  | zero =>
    induction k with
    | zero => simp [reciprocalCoeff,eval_base]
    | succ k ih =>
      rw [step 0 (k+1) hn (by omega)]
      simp only [if_true, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, zero_add, true_or, sub_zero]
      rw [ih (by omega), reciprocalCoeff,reciprocalCoeff,pow_succ]
      ring
  | succ j ih =>
    induction k with
    | zero =>
      rw [step (j+1) 0 hn (by omega)]
      simp only [if_true, Nat.succ_ne_zero, if_false,Nat.add_sub_cancel,add_zero,or_true,sub_zero]
      have axis (m : ℕ) : reciprocalCoeff c m 0 = c^m := by cases m <;> rw [reciprocalCoeff]
      rw [ih _ (by omega),axis,axis,pow_succ]
      ring
    | succ k hk =>
      rw [step (j+1) (k+1) hn (by omega)]
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, or_self]
      rw [ih _ (by omega),hk (by omega), ih _ (by omega),reciprocalCoeff]
      ring

theorem eval_adjacent_model {a b : ℕ} {P : Packet} (hp : Verified a b P) {u v : ℝ}
    (huv : u+v=1) (j k : ℕ) (hn : j+k≤20) :
    let c := evalInt 2 (C a b) u v / evalInt 2 (D a b) u v
    evalInt 40 (adjacent P.inv j k) u v =
      baseEval P u v * (firstShift c j k + firstShift c k j) := by
  dsimp only
  rw [eval_adjacent]
  cases j with
  | zero =>
    cases k with
    | zero => simp [firstShift]
    | succ k =>
      simp only [firstShift,Nat.succ_ne_zero,if_false,if_true,zero_add,Nat.add_sub_cancel]
      rw [eval_inv hp huv 0 k (by omega), reciprocalCoeff_swap _ 0 k]
  | succ j =>
    cases k with
    | zero =>
      simp only [firstShift,Nat.succ_ne_zero,if_false,if_true,add_zero,Nat.add_sub_cancel]
      exact eval_inv hp huv j 0 (by omega)
    | succ k =>
      simp only [firstShift,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
      rw [eval_inv hp huv j (k+1) (by omega),eval_inv hp huv (j+1) k (by omega),
        reciprocalCoeff_swap _ (j+1) k,mul_add]

theorem eval_cross_model {a b : ℕ} {P : Packet} (hp : Verified a b P) {u v : ℝ}
    (huv : u+v=1) (j k : ℕ) (hn : j+k≤20) :
    let c := evalInt 2 (C a b) u v / evalInt 2 (D a b) u v
    evalInt 40 (cross P.inv j k) u v = baseEval P u v * doubleShift c j k := by
  dsimp only
  rw [eval_cross]
  cases j <;> cases k <;> simp [doubleShift]
  apply eval_inv hp huv
  omega

theorem numEval_re (P : Packet) (u v : ℝ) (i : Term) :
    (numEval P u v i).re = evalInt 40 (realNum P (J i) (K i)) u v := by
  simp only [numEval,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,control,evalInt,evalH,beta]
  apply sum_congr rfl
  intro h _
  ring

theorem numEval_im (P : Packet) (u v : ℝ) (i : Term) :
    (numEval P u v i).im = evalInt 40 (P.imag (J i) (K i)) u v := by
  simp only [numEval,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,control,evalInt,evalH,beta]
  apply sum_congr rfl
  intro h _
  ring

theorem eval_model {a b : ℕ} {P : Packet} (hp : Verified a b P) {u v : ℝ}
    (huv : u+v=1) (i : Term) (hn : i.1.val ≠ 0) :
    let d := evalInt 2 (D a b) u v
    let c := evalInt 2 (C a b) u v / d
    let s := evalInt 2 (S a b) u v / d
    numEval P u v i = (baseEval P u v:ℂ)*2*polarModelCoeff c s 0 0 (J i) (K i) := by
  dsimp only
  let j := J i
  let k := K i
  have hjk : j+k ≤ 20 := by
    have hj := i.2.isLt
    have h := i.1.isLt
    dsimp [j,k,J,K]; omega
  have hr := hp.recur i.1 i.2 hn
  change recurrence a b P j k at hr
  obtain ⟨h1,h2⟩ := eval_recurrence hr u v
  let d := evalInt 2 (D a b) u v
  have hd : d ≠ 0 := (eval_den_pos a b huv).ne'
  have h1' := (eq_div_iff hd).2 (by rw [mul_comm _ d]; exact h1 :
    (evalInt 40 (P.inv j k) u v + evalInt 40 (cross P.inv j k) u v)*d =
      evalInt 2 (C a b) u v * evalInt 40 (adjacent P.inv j k) u v)
  have h2' := (eq_div_iff hd).2 (by rw [mul_comm _ d]; exact h2 :
    evalInt 40 (P.imag j k) u v*d =
      evalInt 2 (S a b) u v * evalInt 40 (adjacent P.inv j k) u v)
  rw [eval_adjacent_model hp huv _ _ hjk,eval_cross_model hp huv _ _ hjk] at h1'
  rw [eval_adjacent_model hp huv _ _ hjk] at h2'
  apply Complex.ext
  · rw [numEval_re]
    change evalInt 40 (fun h => P.inv j k h - cross P.inv j k h) u v = _
    rw [show evalInt 40 (fun h => P.inv j k h - cross P.inv j k h) u v =
      evalInt 40 (P.inv j k) u v - evalInt 40 (cross P.inv j k) u v from
      evalH_int_sub 40 _ _ u v]
    change evalInt 40 (P.inv j k) u v - evalInt 40 (cross P.inv j k) u v = _
    rw [eval_cross_model hp huv _ _ hjk,polarModelCoeff_explicit]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,
      Complex.im_ofNat,zero_mul,mul_zero,sub_zero,add_zero,Complex.mul_im,zero_add,
      zero_pow (by decide : 2≠0)]
    dsimp only [j,k,d] at *
    linear_combination h1'
  · rw [numEval_im,polarModelCoeff_explicit]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,
      Complex.im_ofNat,zero_mul,mul_zero,sub_zero,add_zero,Complex.mul_im,zero_add,
      zero_pow (by decide : 2≠0),Real.sqrt_one,one_mul]
    dsimp only [j,k,d] at *
    linear_combination h2'

#print axioms eval_model
end
end Bohr135.Sector
