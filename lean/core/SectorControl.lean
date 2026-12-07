import SectorBase

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Bohr135.Sector
open Finset Bohr135.Bootstrap BidiscBohr.Bernstein

abbrev Term := (n : Fin 21) × Fin (n.val+1)

def J (i : Term) := i.2.val
def K (i : Term) := i.1.val - i.2.val
def W (i : Term) : ℝ := (weightQ i.1:ℚ)

def control (P : Packet) (i : Term) (h : ℕ) : ℂ :=
  ⟨(realNum P (J i) (K i) h:ℝ), (P.imag (J i) (K i) h:ℝ)⟩

def denominator (P : Packet) (h : ℕ) : ℝ := (P.inv 0 0 h:ℝ)
def beta (u v : ℝ) (h : ℕ) := u^(40-h)*v^h

noncomputable def baseEval (P : Packet) (u v : ℝ) : ℝ :=
  ∑ h ∈ range 41, beta u v h * denominator P h

noncomputable def numEval (P : Packet) (u v : ℝ) (i : Term) : ℂ :=
  ∑ h ∈ range 41, (beta u v h:ℂ) * control P i h

theorem W_nonneg (i : Term) : 0 ≤ W i := by
  apply Rat.cast_nonneg.mpr
  unfold weightQ
  split
  · exact sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num [baseRadiusQ])
      (by norm_num [baseRadiusQ,radiusQ]) _)
  · simp only [sub_zero]
    exact pow_nonneg (by norm_num [radiusQ]) _

private theorem int_abs_sq (z : ℤ) : (z.natAbs:ℝ)^2=(z:ℝ)^2 := by
  cases z with
  | ofNat n => simp
  | negSucc n =>
    simp only [Int.natAbs_negSucc, Int.cast_negSucc, Nat.cast_succ]
    ring

theorem norm_control {a b : ℕ} {P : Packet} (hp : Verified a b P) (i : Term) {h : ℕ} (hh : h<41) :
    ‖control P i h‖ ≤ (P.upper (J i) (K i) h:ℝ) * denominator P h / scale := by
  have hg := hp.squares i.1 i.2 ⟨h,hh⟩
  have hd : 0 < denominator P h := by
    unfold denominator
    exact_mod_cast hp.denominator ⟨h,hh⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Complex.sq_norm,Complex.normSq_apply,div_pow,le_div_iff₀ (by norm_num [scale] : 0<(scale:ℝ)^2), mul_pow]
  change ((realNum P (J i) (K i) h:ℝ)*(realNum P (J i) (K i) h:ℝ) +
      (P.imag (J i) (K i) h:ℝ)*(P.imag (J i) (K i) h:ℝ))*(scale:ℝ)^2 ≤
        (P.upper (J i) (K i) h:ℝ)^2*(P.inv 0 0 h:ℝ)^2
  have hr : (((realNum P (J i) (K i) h).natAbs:ℝ)^2 + ((P.imag (J i) (K i) h).natAbs:ℝ)^2)*(scale:ℝ)^2 ≤
        (P.upper (J i) (K i) h:ℝ)^2*((P.inv 0 0 h).natAbs:ℝ)^2 := by exact_mod_cast hg
  simp only [int_abs_sq] at hr
  simpa only [sq] using hr

private theorem fin_sum {n : ℕ} (f : ℕ → ℝ) :
    (∑ j : Fin n, f j) = ∑ j ∈ range n, f j := Fin.sum_univ_eq_sum_range _ _

private theorem sum_cast_control (P : Packet) (h : ℕ) :
    (∑ i : Term, W i * (P.upper (J i) (K i) h:ℝ) / scale) = (sumUpper P h:ℝ) := by
  unfold sumUpper
  push_cast
  rw [Fintype.sum_sigma]
  unfold W J K
  rw [← fin_sum]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  exact congrArg (fun z : ℝ => (weightQ n:ℝ)*z*(scale:ℝ)⁻¹)
    (fin_sum (n:=n.val+1) (fun j => (P.upper j (n.val-j) h:ℝ)))

theorem aggregate_control {a b : ℕ} {P : Packet} (hp : Verified a b P) {h : ℕ} (hh : h<41) :
    (∑ i : Term, W i * ‖control P i h‖) ≤ (maximumQ:ℝ)*denominator P h := by
  have hd : 0 < denominator P h := by
    unfold denominator
    exact_mod_cast hp.denominator ⟨h,hh⟩
  have hs : (sumUpper P h:ℝ) < (maximumQ:ℝ) := (Rat.cast_lt (K:=ℝ)).mpr (hp.sums ⟨h,hh⟩)
  calc
    _ ≤ ∑ i : Term, W i * ((P.upper (J i) (K i) h:ℝ)*denominator P h/scale) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (norm_control hp i hh) (W_nonneg i)
    _ = (∑ i : Term, W i*(P.upper (J i) (K i) h:ℝ)/scale)*denominator P h := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ _ := by rw [sum_cast_control]; exact mul_le_mul_of_nonneg_right hs.le hd.le

theorem base_positive {a b : ℕ} {P : Packet} (hp : Verified a b P) {u v : ℝ}
    (hu : 0≤u) (hv : 0≤v) (huv : u+v=1) : 0 < baseEval P u v := by
  have hd {h : ℕ} (hh : h<41) : 0<denominator P h := by
    unfold denominator
    exact_mod_cast hp.denominator ⟨h,hh⟩
  have hb {h : ℕ} (hh : h∈range 41) : 0 ≤ beta u v h*denominator P h := by
    unfold beta
    exact mul_nonneg (mul_nonneg (pow_nonneg hu _) (pow_nonneg hv _)) (hd (mem_range.mp hh)).le
  unfold baseEval
  apply Finset.sum_pos' (fun h hi => hb hi)
  by_cases h : 0 < u
  · refine ⟨0,by decide,?_⟩
    simp only [beta,Nat.sub_zero,pow_zero,mul_one]
    exact mul_pos (pow_pos h _) (hd (by decide))
  · have h' : v=1 := by linarith
    refine ⟨40,by decide,?_⟩
    simpa [beta,h'] using hd (h:=40) (by decide)

theorem normalized_control {a b : ℕ} {P : Packet} (hp : Verified a b P) {u v : ℝ}
    (hu : 0≤u) (hv : 0≤v) (huv : u+v=1) :
    (∑ i : Term, W i * ‖numEval P u v i‖)/(baseEval P u v) ≤ (maximumQ:ℝ) := by
  apply weighted_control_div
  · exact fun i _ => W_nonneg i
  · intro h hh
    unfold beta
    positivity
  · exact fun h hh => aggregate_control hp (mem_range.mp hh)
  · exact base_positive hp hu hv huv

#print axioms normalized_control
end Bohr135.Sector
