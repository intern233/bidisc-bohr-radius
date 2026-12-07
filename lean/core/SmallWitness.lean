import SmallTable
import OriginalTarget
import GermCalc
open Optim.BohrRadius Bidisc.CoeffGram Finset
open scoped ComplexConjugate BigOperators
namespace BidiscBohr.SmallWitness
noncomputable section
open SmallTable
def val (z : Gauss) : ℂ := (z.1:ℂ)+(z.2:ℂ)*Complex.I
private theorem val_sub (x y : Gauss) : val (sub x y)=val x-val y := by
  simp [sub,val]; ring
private theorem val_mul (x y : Gauss) : val (mul x y)=val x*val y := by
  apply Complex.ext <;> simp [mul,val,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im] <;> ring
@[simp] private theorem val_zero : val (0,0)=0 := by simp [val]
private theorem val_if (h : Prop) [Decidable h] (x : Gauss) : val (if h then x else (0,0))=if h then val x else 0 := by split_ifs <;> simp

def a := ratCoeff (val source0) (val source1) (val source1) (val source2) (val linear) (val linear) (val quad)
def D (p : ℂ × ℂ) : ℂ := 5-4*(p.1+p.2)+5*p.1*p.2
def P (p : ℂ × ℂ) : ℂ := 5+3*Complex.I*(p.1+p.2)-5*p.1*p.2
def f (p : ℂ × ℂ) : ℂ := (4096*D p-P p)/(4096*D p+P p)

private theorem energy (z w : ℂ) :
    2*(P (z,w)*conj (D (z,w))).re =
    (1-‖z‖^2)*‖5*w-(4+3*Complex.I)‖^2+(1-‖w‖^2)*‖5*z-(4+3*Complex.I)‖^2 := by
  simp only [D,P,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,
    Complex.I_re,Complex.I_im]
  norm_num <;> ring

theorem f_schur : IsSchur f := by
  have pos (p : ℂ × ℂ) (hp : p∈unitBidisc) : 0<(P p*conj (D p)).re := by
    obtain ⟨z,w⟩ := p
    have one (u : ℂ) (hu : ‖u‖<1) : 0<1-‖u‖^2 := by nlinarith [norm_nonneg u]
    have nz (u : ℂ) (hu : ‖u‖<1) : 0<‖5*u-(4+3*Complex.I)‖^2 := by
      apply sq_pos_of_pos; apply norm_pos_iff.mpr; intro H
      have he := congrArg norm (sub_eq_zero.mp H)
      have hn : ‖(4+3*Complex.I:ℂ)‖=5 := by
        apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
        norm_num [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
      rw [norm_mul,hn] at he
      norm_num at he
      linarith
    linarith only [energy z w,add_pos (mul_pos (one z hp.1) (nz w hp.2)) (mul_pos (one w hp.2) (nz z hp.1))]
  have gap (p : ℂ × ℂ) (hp : p∈unitBidisc) : ‖4096*D p-P p‖^2<‖4096*D p+P p‖^2 := by
    have h := norm_sq_add_sub_norm_sq_sub 4096 (D p) (P p)
    have e := pos p hp; simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add] at e; norm_num at h; nlinarith only [h,e]
  have ne (p : ℂ × ℂ) (hp : p∈unitBidisc) : 4096*D p+P p≠0 := by
    intro e; have h := gap p hp; rw [e,norm_zero] at h; nlinarith [sq_nonneg ‖4096*D p-P p‖]
  have hd : AnalyticOn ℂ D unitBidisc := by intro p hp; apply AnalyticAt.analyticWithinAt; exact (analyticAt_const.sub (analyticAt_const.mul (analyticAt_fst.add analyticAt_snd))).add ((analyticAt_const.mul analyticAt_fst).mul analyticAt_snd)
  have hP : AnalyticOn ℂ P unitBidisc := by intro p hp; apply AnalyticAt.analyticWithinAt; exact (analyticAt_const.add (analyticAt_const.mul (analyticAt_fst.add analyticAt_snd))).sub ((analyticAt_const.mul analyticAt_fst).mul analyticAt_snd)
  refine ⟨((analyticOn_const.mul hd).sub hP).div ((analyticOn_const.mul hd).add hP) ne, fun p hp => ?_⟩
  rw [f,norm_div,div_le_one (norm_pos_iff.mpr (ne p hp))]
  exact ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (gap p hp)).le

theorem f_germ : HasBidiscCoefficients f a := by
  apply germ_congr (hasBidiscCoefficients_rat ..)
  intro p _
  let z := p.1;let w := p.2
  have hn : ratNum (val source0) (val source1) (val source1) (val source2) z w=(4096*D p-P p)/20485 := by
    norm_num [ratNum,source0,source1,source2,val,z,w,D,P]; ring
  have hd : ratDen (val linear) (val linear) (val quad) z w=(4096*D p+P p)/20485 := by
    norm_num [ratDen,linear,quad,val,z,w,D,P]; ring
  change ratNum _ _ _ _ z w / ratDen _ _ _ z w = _
  rw [hn,hd,div_div_div_cancel_right₀ (by norm_num : (20485:ℂ)≠0)]
  rfl

private theorem row_good (j k : ℕ) (hn : j+k≤24) : cell j k=SmallTable.rec j k ∧
    0≤lower (j+k) j ∧ (lower (j+k) j)^2 ≤ (cell j k).1^2+(cell j k).2^2 := by
  have h := of_decide_eq_true (all ⟨j+k,by omega⟩ ⟨j,by change j < j+k+1; omega⟩)
  simpa only [Nat.add_sub_cancel_left] using h

theorem actual (j k : ℕ) (hn : j+k≤24) : a j k=val (cell j k) := by
  induction j generalizing k with
  | zero =>
    induction k with
    | zero => rw [(row_good 0 0 (by decide)).1]; simp only [a,ratCoeff.eq_1,SmallTable.rec]
    | succ k ih =>
      rw [(row_good 0 (k+1) hn).1]
      simp only [a,ratCoeff.eq_3,SmallTable.rec,val_sub,val_mul,val_if]
      rw [← ih (by omega)];rfl
  | succ j ih =>
    induction k with
    | zero =>
      rw [(row_good (j+1) 0 hn).1]
      simp only [a,ratCoeff.eq_2,SmallTable.rec,val_sub,val_mul,val_if]
      rw [← ih 0 (by omega)];rfl
    | succ k ihk =>
      rw [(row_good (j+1) (k+1) hn).1]
      simp only [a,ratCoeff.eq_4,SmallTable.rec,val_sub,val_mul,val_if]
      rw [← ih (k+1) (by omega),← ihk (by omega),← ih k (by omega)];rfl

private theorem lower_entry (j k : ℕ) (hn : j+k≤24) : (lower (j+k) j:ℝ) ≤ ‖a j k‖ := by
  rw [actual j k hn]
  obtain ⟨_,hlo,h⟩ := row_good j k hn
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [Complex.sq_norm,Complex.normSq_apply,val,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ratCast_re,Complex.ratCast_im,mul_one,mul_zero,zero_mul,sub_zero,zero_add,add_zero]
  simpa only [sq] using (show ((lower (j+k) j:ℝ))^2 ≤ ((cell j k).1:ℝ)^2+((cell j k).2:ℝ)^2 from by exact_mod_cast h)

private theorem range_cast (n : ℕ) (g : ℕ → ℚ) : (((List.range n).map g).sum:ℚ) = ∑ i ∈ range n,g i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

/-- The concrete rational example of page 13 already exceeds one in degree 24. -/
theorem explicit_witness_303 : IsSchur f ∧ HasBidiscCoefficients f a ∧
    (1+6/100000000:ℝ) < ∑ n ∈ range 25, ∑ j ∈ range (n+1), ‖a j (n-j)‖*(303/1000:ℝ)^n := by
  refine ⟨f_schur,f_germ,?_⟩
  have H := SmallTable.total
  simp only [SmallTable.layer,range_cast,Finset.sum_mul] at H
  have HH := (Rat.cast_lt (K:=ℝ)).mpr H
  push_cast at HH
  apply HH.trans_le
  apply Finset.sum_le_sum; intro n hn
  apply Finset.sum_le_sum; intro j hj
  have h := lower_entry j (n-j) (by have := mem_range.mp hn; have := mem_range.mp hj; omega)
  rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hj))] at h
  exact mul_le_mul_of_nonneg_right h (by positivity)

#print axioms explicit_witness_303
end
end BidiscBohr.SmallWitness
