import Bootstrap

/-! Absolute summability and explicit numerical tail estimates for the
operator support (pp. 9--12). Certified by rational arithmetic in the kernel. -/
namespace BidiscBohr.Support
open Finset
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def R : ℚ := 30282530/100000000
def Rg : ℚ := 303/1000
def rootUpper (n : ℕ) : ℚ := ((((n+1)*10^18).sqrt+1 : ℕ):ℚ) / 10^9
private theorem root_checked : ∀ n : Fin 51, (n.val+1 : ℚ) ≤ rootUpper n ^ 2 := by decide +kernel
private theorem root_bound (n : ℕ) (hn : n<51) : Real.sqrt (n+1) ≤ (rootUpper n : ℝ) := by
  have h := root_checked ⟨n,hn⟩
  apply (Real.sqrt_le_left (by unfold rootUpper; positivity)).2
  exact_mod_cast h

private theorem geometric_fourth (r : ℚ) (hr : 0≤r) (hr' : r≤Rg) (j : ℕ) :
    (((j:ℝ)+53)^4 * (r:ℝ)^(j+51)) ≤ (53^4 * (r:ℝ)^51) * (1/2:ℝ)^j := by
  have h := one_add_mul_le_pow (R:=ℝ) (a:=1/53) (by norm_num) j
  have hlin : (j:ℝ)+53 ≤ 53*(54/53:ℝ)^j := by
    convert (show (j:ℝ)+53 ≤ 53*(1+1/53:ℝ)^j by linarith) using 1 <;> norm_num
  have har : 0 ≤ (r:ℝ) := Rat.cast_nonneg.mpr hr
  have ht : (r:ℝ) ≤ (303/1000:ℝ) := by simpa only [Rg,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hr'
  have hrat : (r:ℝ)*(54/53:ℝ)^4 ≤ 1/2 := by linarith
  calc
    _ ≤ (53*(54/53:ℝ)^j)^4 * (r:ℝ)^(j+51) := by gcongr
    _ = (53^4*(r:ℝ)^51)*((r:ℝ)*(54/53:ℝ)^4)^j := by
      rw [pow_add,mul_pow,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm j 4]; ring
    _ ≤ _ := by gcongr

private theorem majorize_series (r : ℚ) (hr : 0≤r) (hr' : r≤Rg) (f : ℕ → ℝ) (b : ℕ → ℚ)
    (h0 : ∀ n, 0≤f n) (hhead : ∀ n, n<51 → f n ≤ (b n:ℝ))
    (ht : ∀ j, f (j+51) ≤ ((j:ℝ)+53)^4 * (r:ℝ)^(j+51)) :
    Summable f ∧ (∑' n, f n) ≤ ((∑ n ∈ range 51, b n) + 2*53^4*r^51 : ℚ) := by
  let g (j : ℕ) : ℝ := (53^4 * (r:ℝ)^51) * (1/2:ℝ)^j
  have hg : Summable g := (summable_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).mul_left _
  have hle (j : ℕ) : f (j+51) ≤ g j := (ht j).trans (geometric_fourth r hr hr' j)
  have hs := Summable.of_nonneg_of_le (fun j => h0 (j+51)) hle hg
  have hf := (summable_nat_add_iff 51).mp hs
  refine ⟨hf,?_⟩
  rw [← hf.sum_add_tsum_nat_add 51]
  have htail := hs.tsum_le_tsum hle hg
  unfold g at htail
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at htail
  have hfin := Finset.sum_le_sum (s:=range 51) (fun n hn => hhead n (mem_range.mp hn))
  push_cast
  norm_num at htail
  linarith

def Kterm (r : ℝ) (d : ℕ) : ℝ := (d:ℝ)^2 * Real.sqrt (d+1) * r^d
def symTerm (r : ℝ) (d : ℕ) : ℝ :=
   ((d:ℝ)+2)*((d:ℝ)+1)*d/3 * Real.sqrt (d+1) * r^d

private theorem big (d : ℕ) : (d:ℝ)^2 * Real.sqrt (d+1) ≤ ((d:ℝ)+2)^4 ∧
    ((d:ℝ)+2)*((d:ℝ)+1)*d/3 * Real.sqrt (d+1) ≤ ((d:ℝ)+2)^4 := by
  have hx : (1:ℝ) ≤ d+1 := by linarith [Nat.cast_nonneg (α:=ℝ) d]
  have hh := Real.sqrt_le_self_iff.mpr (Or.inr hx)
  have h1 : (d:ℝ)^2 ≤ ((d:ℝ)+2)^2 := by gcongr <;> linarith
  have h2 : Real.sqrt (d+1:ℝ) ≤ ((d:ℝ)+2)^2 := hh.trans (by nlinarith [sq_nonneg (d:ℝ)])
  constructor
  · calc
      _ ≤ ((d:ℝ)+2)^2 * ((d:ℝ)+2)^2 := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  · have h3 : (d:ℝ)/3 ≤ d+2 := by linarith
    calc
      _ = ((d:ℝ)+2)*((d:ℝ)+1)*((d:ℝ)/3)*Real.sqrt (d+1) := by ring
      _ ≤ ((d:ℝ)+2)*((d:ℝ)+2)*((d:ℝ)+2)*((d:ℝ)+2) := by gcongr <;> linarith
      _ = _ := by ring

def kHead (n : ℕ) : ℚ := (n:ℚ)^2 * rootUpper n * R^n
def symHead (n : ℕ) : ℚ := if 12<n then
  ((n:ℚ)+2)*((n:ℚ)+1)*n/3 * rootUpper n * Rg^n else 0

private theorem k_num : (∑ n ∈ range 51,kHead n)+2*53^4*R^51 < (2149/1000:ℚ) := by decide +kernel
private theorem sym_num : (∑ n ∈ range 51,symHead n)+2*53^4*Rg^51 < (1085/1000000:ℚ) := by decide +kernel

theorem comparison_K : Summable (Kterm (R:ℝ)) ∧ (∑' n,Kterm (R:ℝ) n) < 2149/1000 := by
  have hr : 0≤(R:ℝ) := by norm_num [R]
  obtain ⟨hs,he⟩ := majorize_series R (by norm_num [R]) (by norm_num [R,Rg]) (Kterm (R:ℝ)) kHead
    (fun n => by unfold Kterm; positivity)
    (fun n hn => by unfold Kterm kHead; push_cast; gcongr; exact root_bound n hn)
    (fun j => by
      have hh : ((j+51:ℕ):ℝ)+2 = (j:ℝ)+53 := by push_cast; ring
      rw [← hh]; exact mul_le_mul_of_nonneg_right (big (j+51)).1 (pow_nonneg hr _))
  refine ⟨hs,he.trans_lt ?_⟩
  simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).mpr k_num

theorem symbol_tail : Summable (fun d => if 12<d then symTerm (Rg:ℝ) d else 0) ∧
    (∑' d, if 12<d then symTerm (Rg:ℝ) d else 0) < 1085/1000000 := by
  have hr : 0≤(Rg:ℝ) := by norm_num [Rg]
  obtain ⟨hs,he⟩ := majorize_series Rg (by norm_num [Rg]) le_rfl
    (fun d => if 12<d then symTerm (Rg:ℝ) d else 0) symHead
    (fun n => by split_ifs <;> first | exact le_rfl | unfold symTerm; positivity)
    (fun n hn => by
      by_cases h : 12 < n
      · simp only [symHead,if_pos h,symTerm]
        push_cast
        gcongr
        exact root_bound n hn
      · simp [symHead,h])
    (fun j => by
      have hh : ((j+51:ℕ):ℝ)+2 = (j:ℝ)+53 := by push_cast; ring
      rw [if_pos (by omega : 12<j+51),← hh]
      exact mul_le_mul_of_nonneg_right (big (j+51)).2 (pow_nonneg hr _))
  refine ⟨hs,he.trans_lt ?_⟩
  simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).mpr sym_num
#print axioms comparison_K
#print axioms symbol_tail
end
end BidiscBohr.Support
