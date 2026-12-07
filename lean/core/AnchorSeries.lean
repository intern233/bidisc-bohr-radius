import AnchorCoordinates
import AnchorTail
namespace BidiscBohr.Anchor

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

theorem series_enclosure (p : Params) (rows : Array (Array Cell)) (total : ℕ) (θ r : ℝ)
    (hr : 0<r) (hR : r≤5/16) (hθ : θ∈Original.angles)
    (ha : (p.a:ℝ) = p.d*r*Real.cos θ) (hb : (p.b:ℝ) = p.d*r*Real.sin θ)
    (he : (p.e:ℝ) = p.d*r^2) (hA : 0≤p.a) (hE : 0≤p.e) (hD : 0<p.d)
    (hC : 3*(2*p.a+p.e) ≤ 2*p.d) (hscale : p.scale = 10^80)
    (h : ∀ n ≤ 160, rowOK p rows n = true)
    (ht : (List.range 161).foldl (fun z n => z+rowSum rows n) 0 = total) :
    |(10:ℝ)^80*Original.phi r θ-(total:ℝ)|≤200000 := by
  obtain ⟨hX,hY⟩ := actual_solves p θ r ha hb he
  have hs : (p.scale:ℝ) = (10:ℝ)^80 := by exact_mod_cast hscale
  have hp : 0 ≤ (p.scale:ℝ) := by rw [hs]; positivity
  have hc (j k : ℕ) (hn : j+k≤160) := cells_enclose_norm p rows 160
    (scaled r θ p.scale) hX hY hA hE hD hC h j k hn
  have hl (n : ℕ) (hn : n≤160) :
      |(10:ℝ)^80*layer r θ n - (rowSum rows n:ℝ)| ≤ (161:ℝ)*7 := by
    rw [rowSum,map_range_nat,Nat.cast_sum,layer,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.range (n+1), (7:ℝ) := by
        apply Finset.sum_le_sum; intro j hj
        have H := hc j (n-j) (by have := Finset.mem_range.mp hj; omega)
        rwa [scaled_norm θ r _ hr.le hp,hs] at H
      _ ≤ _ := by simp; exact_mod_cast (by omega : n+1 ≤ 161)
  rw [fold_range_nat] at ht
  have hsum : |(10:ℝ)^80*(∑ n ∈ Finset.range 161, layer r θ n)-(total:ℝ)|≤161*(161*7) := by
    rw [←ht,Nat.cast_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ Finset.range 161, (161:ℝ)*7 := Finset.sum_le_sum fun n hn => hl n (by have := Finset.mem_range.mp hn; omega)
      _ = _ := by simp
  obtain ⟨htl,htu⟩ := angular_tail hr hR hθ
  have ht₁ := mul_nonneg (by positivity : 0 ≤ (10:ℝ)^80) htl
  have ht₂ := mul_le_mul_of_nonneg_left htu (by positivity : 0 ≤ (10:ℝ)^80)
  have hab := abs_le.mp hsum
  norm_num at ht₂
  apply abs_le.mpr
  constructor <;> linarith

end BidiscBohr.Anchor
