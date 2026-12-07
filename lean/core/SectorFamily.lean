import SectorCover
import FamilyTail

namespace Bohr135.Sector
open Finset Bohr135.Bootstrap BidiscBohr.Original

private theorem family_finite_sum (θ : ℝ) :
    (∑ i : Term, W i*(2*‖coeff θ (J i) (K i)‖)) =
      ∑ n ∈ range 21, familyLayer θ n := by
  rw [Fintype.sum_sigma]
  rw [← Fin.sum_univ_eq_sum_range (fun n => familyLayer θ n)]
  apply Finset.sum_congr rfl
  intro n _
  change (∑ j : Fin (n.val+1), (weightQ n:ℝ)*(2*‖coeff θ j (n.val-j.val)‖)) = _
  rw [← Finset.mul_sum]
  unfold familyLayer
  rw [Fin.sum_univ_eq_sum_range (fun j => 2*‖coeff θ j (n.val-j)‖)]

theorem original_family_agreement (θ : ℝ) {x u v : ℝ} {a b : ℕ} {P : Packet}
    (hp : Verified a b P) (hc : Chart x a b u v)
    (hcoeff : ∀ i : Term, i.1.val ≠ 0 → numEval P u v i =
      (baseEval P u v:ℂ)*2*coeff θ (J i) (K i)) :
    (∑ n ∈ range 21, familyLayer θ n) =
      (∑ i : Term, W i*‖numEval P u v i‖)/baseEval P u v := by
  have hd := base_positive hp hc.1 hc.2.1 hc.2.2.1
  rw [eq_div_iff hd.ne',← family_finite_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hn : i.1.val=0
  · have hw : W i=0 := by simp [W,weightQ,hn]
    simp [hw]
  · rw [hcoeff i hn, norm_mul, norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
    norm_num
    ring

theorem original_total_of_cell (θ : ℝ) {x u v : ℝ} {a b : ℕ} {P : Packet}
    (hp : Verified a b P) (hc : Chart x a b u v)
    (hcoeff : ∀ i : Term, i.1.val ≠ 0 → numEval P u v i =
      (baseEval P u v:ℂ)*2*coeff θ (J i) (K i)) :
    (certificateQ:ℝ)-1 + (∑' n, familyLayer θ n) ≤ 1468731/10000000000000 :=
  (centered_series_from_packet hp hc _ (familyLayer_nonneg θ) (familyLayer_tail θ)
    (original_family_agreement θ hp hc hcoeff)).2

#print axioms original_total_of_cell
end Bohr135.Sector
