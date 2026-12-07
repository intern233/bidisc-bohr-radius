import CenterAnchorCertified
import Mathlib.Algebra.Order.Ring.Pow
namespace BidiscBohr.Anchor
open Original Finset
private theorem map_range_nat (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

private theorem fold_range_nat (f : ℕ → ℕ) (n : ℕ) :
    (List.range n).foldl (fun z i => z+f i) 0 = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

private theorem single_layer_enclosure (p : Params) (rows : Array (Array Cell)) (θ r : ℝ)
    (hr : 0<r) 
    (ha : (p.a:ℝ) = p.d*r*Real.cos θ) (hb : (p.b:ℝ) = p.d*r*Real.sin θ)
    (he : (p.e:ℝ) = p.d*r^2) (hA : 0≤p.a) (hE : 0≤p.e) (hD : 0<p.d)
    (hC : 3*(2*p.a+p.e) ≤ 2*p.d) (hscale : p.scale = 10^80)
    (h : ∀ n ≤ 160, rowOK p rows n = true)
    (n : ℕ) (hn : n≤160) : |(10:ℝ)^80*layer r θ n-(rowSum rows n:ℝ)| ≤ 161*7 := by
  obtain ⟨hX,hY⟩ := actual_solves p θ r ha hb he
  have hs : (p.scale:ℝ) = (10:ℝ)^80 := by exact_mod_cast hscale
  have hp : 0 ≤ (p.scale:ℝ) := by rw [hs]; positivity
  have hc (j k : ℕ) (hn : j+k≤160) := cells_enclose_norm p rows 160
    (scaled r θ p.scale) hX hY hA hE hD hC h j k hn
  rw [rowSum,map_range_nat,Nat.cast_sum,layer,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range (n+1), (7:ℝ) := by
      apply Finset.sum_le_sum; intro j hj
      have H := hc j (n-j) (by have := Finset.mem_range.mp hj; omega)
      rwa [scaled_norm θ r _ hr.le hp,hs] at H
    _ ≤ _ := by simp; exact_mod_cast (by omega : n+1 ≤ 161)
namespace Center
private theorem enclosure_degree (n : ℕ) (hn : n≤160) :
    |(10:ℝ)^80*layer lo angle n-(rowSum rows n:ℝ)| ≤ 161*7 := by
  apply single_layer_enclosure par rows angle lo endpoints_ordered.1 _ _ _ _ _ _ _ _ checked n hn
  · rw [angle,(double_arctan_coordinates t).1]; norm_num [par,t,tnum,tden,lo,lowerNumerator]
  · rw [angle,(double_arctan_coordinates t).2]; norm_num [par,t,tnum,tden,lo,lowerNumerator]
  · norm_num [par,lo,lowerNumerator]
  all_goals decide +kernel

private def total150 : ℕ := 99999999999999999999999999999999999999999999999999999999999991799024744292402341
private theorem trunc_lo :
    1-83/(10:ℝ)^63 ≤ ∑ n ∈ range 151, layer lo angle n := by
  have h := prefix151.2
  change (List.range 151).foldl (fun z n => z+rowSum rows n) 0=total150 at h
  rw [fold_range_nat] at h
  have s : (total150:ℝ)-(10:ℝ)^80*(∑ n ∈ range 151,layer lo angle n) ≤ 151*(161*7) := by
    rw [←h,Nat.cast_sum,mul_sum,←sum_sub_distrib]
    calc
      _ ≤ ∑ _n ∈ range 151,(161:ℝ)*7 := by
        apply sum_le_sum
        intro n hn
        have e := (abs_le.mp (enclosure_degree n (by have := mem_range.mp hn;omega))).1
        linarith only [e]
      _ = _ := by simp
  norm_num [total150] at s ⊢
  linarith only [s]

private theorem derivative_prefix :
    (26/5:ℝ)*lo ≤ ∑ n ∈ range 7,(n:ℝ)*layer lo angle n := by
  have e1 := (abs_le.mp (enclosure_degree 1 (by decide))).1
  rw [sum_from_row rows 1 row1 60565055898197518964366838812634771145133455382344550645150153999999999999999998 get1 rfl localSum1] at e1
  have e2 := (abs_le.mp (enclosure_degree 2 (by decide))).1
  rw [sum_from_row rows 2 row2 25803907049834103454443761245759409472835012336285297744257624601470550869990095 get2 rfl localSum2] at e2
  have e3 := (abs_le.mp (enclosure_degree 3 (by decide))).1
  rw [sum_from_row rows 3 row3 9211379643780345815660659168986790421820449909856115732968448483160366394720860 get3 rfl localSum3] at e3
  have e4 := (abs_le.mp (enclosure_degree 4 (by decide))).1
  rw [sum_from_row rows 4 row4 2993465704770231637923366655159934638825705896066640396559143888855461919206401 get4 rfl localSum4] at e4
  have e5 := (abs_le.mp (enclosure_degree 5 (by decide))).1
  rw [sum_from_row rows 5 row5 959126790789770372596708322328031180886816746821648282117921738170230565287284 get5 rfl localSum5] at e5
  have e6 := (abs_le.mp (enclosure_degree 6 (by decide))).1
  rw [sum_from_row rows 6 row6 315131208460454090624244124310526103744352477136422798226836723206463554179826 get6 rfl localSum6] at e6
  norm_num [lo,lowerNumerator,sum_range_succ] at *
  linarith only [e1,e2,e3,e4,e5,e6]

private theorem layer_rescale (r s θ : ℝ) (n : ℕ) : layer (r*s) θ n=r^n*layer s θ n := by
  unfold layer
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have jj : j+(n-j)=n := by have := mem_range.mp hj; omega
  simp only [weight,jj,mul_pow]
  ring

/-- The manuscript's exact rational half-angle at its upper endpoint, through
degree 150. All radii and all cell estimates are checked in Lean. -/
theorem explicit_upper_150 :
    1+2/(10:ℝ)^62 < ∑ n ∈ range 151,layer hi angle n := by
  let x := hi/lo
  have hlo := endpoints_ordered.1
  have hx : 1≤x := (one_le_div hlo).mpr endpoints_ordered.2.1.le
  have he : x*lo=hi := div_mul_cancel₀ _ hlo.ne'
  have pos (n : ℕ) : 0≤layer lo angle n := sum_nonneg (fun j _ => mul_nonneg (by norm_num) (weight_nonneg _ hlo.le _))
  have step (n : ℕ) : (x-1)*((n:ℝ)*layer lo angle n) ≤ layer hi angle n - layer lo angle n := by
    rw [←he,layer_rescale]
    have a := mul_le_mul_of_nonneg_right (one_add_mul_sub_le_pow (by linarith : -1≤x) n) (pos n)
    linarith only [a]
  have le₀ : (x-1)*(∑ n ∈ range 7,(n:ℝ)*layer lo angle n) ≤
      (∑ n ∈ range 151,layer hi angle n)-(∑ n ∈ range 151,layer lo angle n) := by
    rw [←sum_sub_distrib,mul_sum]
    apply (sum_le_sum (s:=range 7) (fun n _ => step n)).trans
    apply sum_le_sum_of_subset_of_nonneg (range_mono (by decide))
    intro n _ _
    exact (mul_nonneg (sub_nonneg.mpr hx) (mul_nonneg (by positivity) (pos n))).trans (step n)
  have ll := (mul_le_mul_of_nonneg_left derivative_prefix (sub_nonneg.mpr hx)).trans le₀
  have xx : (x-1)*((26/5:ℝ)*lo)=(26/5:ℝ)*(hi-lo) := by
    calc _ = (26/5:ℝ)*(x*lo-lo) := by ring
         _ = _ := by rw [he]
  rw [xx] at ll
  have h := trunc_lo
  norm_num [hi,lo,lowerNumerator] at ll h ⊢
  linarith only [ll,h]
#print axioms explicit_upper_150
end Center
end BidiscBohr.Anchor
