import RawSectorDefs
import SectorAgreement
import FamilyEnvelope
import FamilyTail

namespace BidiscBohr.RawSector
open Bohr135.Sector Bohr135.Bootstrap BidiscBohr.Bernstein Finset Original
theorem w_nonneg (i : Term) : 0 ≤ w i := by
  apply Rat.cast_nonneg.mpr
  unfold wQ
  split
  · exact le_rfl
  · exact pow_nonneg (by norm_num [rQ]) _

private theorem cast_sum (P : Packet) (h : ℕ) :
    (∑ i : Term, w i*(P.upper (J i) (K i) h:ℝ)/scale) = (controlSum P h : ℝ) := by
  unfold controlSum
  push_cast
  rw [Fintype.sum_sigma]
  unfold w J K
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  exact congrArg (fun z : ℝ => (wQ n:ℝ)*z*(scale:ℝ)⁻¹) (Fin.sum_univ_eq_sum_range (fun j => (P.upper j (n.val-j) h:ℝ)) (n.val+1))

private theorem agg {B : ℚ} {a b : ℕ} {P : Packet} (hp : Verified a b P) (hs : ∀ h : Fin 41, controlSum P h ≤ B)
    {h : ℕ} (hh : h<41) : (∑ i : Term, w i * ‖control P i h‖) ≤ (B:ℝ)*denominator P h := by
  have hd : 0 < denominator P h := by unfold denominator; exact_mod_cast hp.denominator ⟨h,hh⟩
  have hcap : (controlSum P h : ℝ) ≤ (B:ℝ) := Rat.cast_le.mpr (hs ⟨h,hh⟩)
  calc
    _ ≤ ∑ i : Term, w i*((P.upper (J i) (K i) h:ℝ)*denominator P h/scale) := by
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (norm_control hp i hh) (w_nonneg _))
    _ = (∑ i : Term, w i*(P.upper (J i) (K i) h:ℝ)/scale)*denominator P h := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
    _ ≤ _ := (cast_sum P h) ▸ mul_le_mul_of_nonneg_right hcap hd.le

private noncomputable def layer (θ : ℝ) (n : ℕ) : ℝ :=
  (wQ n:ℝ) * ∑ j ∈ range (n+1), 2*‖coeff θ j (n-j)‖

theorem sum_prefix {B : ℚ} {θ : ℝ} (hθ : θ ∈ angles) {a b : ℕ} {P : Packet} {u v : ℝ}
    (hp : Verified a b P) (hc : Chart (halfAngle θ) a b u v) (hs : ∀ h : Fin 41, controlSum P h ≤ B) :
    ∑ n ∈ range 21, layer θ n ≤ (B:ℝ) := by
  have hd := base_positive hp hc.1 hc.2.1 hc.2.2.1
  have hn : (∑ i : Term, w i*‖numEval P u v i‖)/baseEval P u v ≤ (B:ℝ) := by
    apply weighted_control_div
    · exact fun i _ => w_nonneg i
    · intro h _; exact mul_nonneg (pow_nonneg hc.1 _) (pow_nonneg hc.2.1 _)
    · exact fun h hh => agg hp hs (mem_range.mp hh)
    · exact hd
  have hrel : (∑ i : Term, w i * ‖numEval P u v i‖) =
      (∑ i : Term, w i*(2*‖coeff θ (J i) (K i)‖))*baseEval P u v := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hz : i.1.val=0
    · have hw : w i=0 := by simp [w,wQ,hz]
      simp [hw]
    · rw [numEval_eq_original hθ hp hc i hz, norm_mul, norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
      norm_num; ring
  rw [hrel,mul_div_cancel_right₀ _ hd.ne'] at hn
  convert hn using 1
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range (fun n => layer θ n)]
  apply Finset.sum_congr rfl
  intro n _
  change _ = ∑ j : Fin (n.val+1), (wQ n:ℝ)*(2*‖coeff θ j (n.val-j.val)‖)
  rw [← Finset.mul_sum]
  unfold layer
  rw [Fin.sum_univ_eq_sum_range (fun j => 2*‖coeff θ j (n.val-j)‖)]

private theorem grouped {θ : ℝ} (hθ : θ ∈ angles) : HasSum (layer θ) (phi (rQ:ℝ) θ) := by
  let F (i : ℕ × ℕ) := 2 * weight (coeff θ) (rQ:ℝ) i
  have hunit : (rQ:ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num [rQ]
  have h : HasSum F (phi (rQ:ℝ) θ) := (phi_summable family_uniform_envelope hunit hθ).hasSum.mul_left 2
  have h' := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.2 h
  have hg : HasSum (fun n => ∑ jk ∈ Finset.antidiagonal n, F jk) (phi (rQ:ℝ) θ) := by
    refine h'.sigma fun n => ?_
    change HasSum (fun c : Finset.antidiagonal n => F c.val) (∑ jk ∈ Finset.antidiagonal n, F jk)
    simpa [Finset.sum_coe_sort, Finset.sum_attach] using hasSum_fintype (fun c : Finset.antidiagonal n => F c)
  apply hg.congr_fun
  intro n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  by_cases hz : n=0
  · subst n; simp [F,weight,layer,wQ]
  · simp only [layer,wQ,hz,if_false,Rat.cast_pow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hd : j+(n-j)=n := by simp only [mem_range] at hj; omega
    simp [F,weight,hd]; ring

theorem actual_bound_of_cell_general {B : ℚ} {θ : ℝ} (hθ : θ ∈ angles) {a b : ℕ} {P : Packet} {u v : ℝ}
    (hp : Verified a b P) (hc : Chart (halfAngle θ) a b u v) (hs : ∀ h : Fin 41, controlSum P h ≤ B) :
    phi (rQ:ℝ) θ ≤ (B:ℝ) + 84*(radiusQ:ℝ)^21 := by
  have pos (n : ℕ) : 0 ≤ layer θ n := by
    unfold layer; apply mul_nonneg
    · apply Rat.cast_nonneg.mpr
      unfold wQ; split <;> first | exact le_rfl | exact pow_nonneg (by norm_num [rQ]) _
    · positivity
  have tail (n : ℕ) (hn : 21 ≤ n) : layer θ n ≤ 2*(n:ℝ)*(radiusQ:ℝ)^n := by
    have h := familyLayer_tail θ n hn
    apply le_trans _ h
    have hp' : 0 ≤ (rQ:ℝ) := by norm_num [rQ]
    have hle : (rQ:ℝ) ≤ (radiusQ:ℝ) := by norm_num [rQ,radiusQ]
    have hm := pow_le_pow_left₀ hp' hle n
    have h0 : n ≠ 0 := by omega
    have h10 : ¬ n ≤ 10 := by omega
    simp [layer,familyLayer,wQ,weightQ,h0,h10] at *
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  rw [← (grouped hθ).tsum_eq]
  exact (linear_tail pos tail).2.trans (add_le_add_left (sum_prefix hθ hp hc hs) _)

theorem actual_bound_of_cell {θ : ℝ} (hθ : θ ∈ angles) {a b : ℕ} {P : Packet} {u v : ℝ}
    (hp : Verified a b P) (hc : Chart (halfAngle θ) a b u v) (hs : RawBounds P) :
    phi (rQ:ℝ) θ ≤ (cap:ℝ) + 84*(radiusQ:ℝ)^21 := actual_bound_of_cell_general hθ hp hc hs

end BidiscBohr.RawSector
