import NewmanLayer

/-! Numeric summation of Newman's homogeneous-layer bound. A rational
reserve for each degree, verified by integer/rational arithmetic, telescopes.
Degrees 24 and above use the elementary linear reserve 4n. -/

namespace BidiscBohr.NewmanSum
open Optim.BohrRadius Optim.BohrRadius.PositiveReal
noncomputable section

def r : ℝ := 3006282829 / 10000000000

private def numerators : List ℕ := [100000000000000,332636700019161,441198342150930,526748941080123,599872965466575,664850836849104,723941337953023,778514207441480,829475998808499,877464260230655,922947959367315,966284424510609,1007754372000668,1047586228198878,1085978903770266,1123139257419074,1159380563982159,1195431649063112,1233451890695608,1280397671032803,1359213040047164,1546048311102694,2094058370153189,3845197820502544]

private def reserve (n : ℕ) : ℝ :=
  if n < 24 then ((numerators[n]?.getD 0 : ℕ) : ℝ) / 100000000000000 else 4 * n

private theorem reserve_nonneg (n : ℕ) : 0 ≤ reserve n := by
  unfold reserve
  split <;> positivity

private theorem sqrt_estimate {x y : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 4*x ≤ y^2) :
    2*Real.sqrt x ≤ y := by
  have h : Real.sqrt x ≤ y/2 := (Real.sqrt_le_iff).2 ⟨by positivity, by nlinarith⟩
  linarith

private theorem local_cost (n : ℕ) :
    2*Real.sqrt n ≤ reserve n - r*reserve (n+1) := by
  by_cases hn : n < 24
  · interval_cases n <;> apply sqrt_estimate (by norm_num) <;>
      norm_num [reserve, numerators, r]
  · have hn' : ¬ n+1 < 24 := by omega
    simp only [reserve, if_neg hn, if_neg hn', Nat.cast_add, Nat.cast_one]
    have hbig : (24 : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_not_gt hn)
    have hrt : Real.sqrt n ≤ n :=
      (Real.sqrt_le_iff).2 ⟨by positivity, by nlinarith [sq_nonneg ((n:ℝ)-1)]⟩
    unfold r
    linarith

theorem weighted_sum_le (K : ℕ) :
    ∑ n ∈ Finset.range K, 2 * Real.sqrt (n:ℝ) * r^n ≤ 1 := by
  have hr : 0 ≤ r := by norm_num [r]
  have step (n : ℕ) := mul_le_mul_of_nonneg_right (local_cost n) (pow_nonneg hr n)
  have total : ∀ k : ℕ, (∑ n ∈ Finset.range k, 2*Real.sqrt (n:ℝ)*r^n) +
      r^k * reserve k ≤ 1 := by
    intro k
    induction k with
    | zero => norm_num [reserve,numerators]
    | succ k ih =>
      rw [Finset.sum_range_succ,pow_succ]
      linarith only [ih,step k]
  exact (le_add_of_nonneg_right (mul_nonneg (pow_nonneg hr K) (reserve_nonneg K))).trans (total K)

def LayerBound (a : ℕ → ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∑ jk ∈ Finset.antidiagonal n, ‖a jk.1 jk.2‖) ≤ 2 * Real.sqrt n

theorem finite_majorant_of_layer (a : ℕ → ℕ → ℂ) (layers : LayerBound a) (N : ℕ) :
    finiteMajorant (withoutConstant a) r N ≤ 1 := by
  let term (p : ℕ × ℕ) := ‖withoutConstant a p.1 p.2‖ * r^(p.1+p.2)
  have hr : 0 ≤ r := by norm_num [r]
  let degrees := Finset.range (2*N+1)
  have hsub : Finset.range (N+1) ×ˢ Finset.range (N+1) ⊆
      degrees.biUnion (fun n => Finset.antidiagonal n) := by
    intro p hp
    have ⟨hj,hk⟩ := Finset.mem_product.mp hp
    refine Finset.mem_biUnion.mpr ⟨p.1+p.2, Finset.mem_range.mpr ?_, Finset.mem_antidiagonal.mpr rfl⟩
    simp only [Finset.mem_range] at hj hk
    omega
  have hdis : ∀ i ∈ degrees, ∀ j ∈ degrees, i ≠ j →
      Disjoint (Finset.antidiagonal i) (Finset.antidiagonal j) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr (fun p hp hq => hij ?_)
    exact (Finset.mem_antidiagonal.mp hp).symm.trans (Finset.mem_antidiagonal.mp hq)
  have hlayer (n : ℕ) : ∑ p ∈ Finset.antidiagonal n, term p ≤ 2*Real.sqrt n*r^n := by
    cases n with
    | zero => simp [term, withoutConstant]
    | succ n =>
      have heq : ∀ p ∈ Finset.antidiagonal (n+1),
          term p = ‖a p.1 p.2‖ * r^(n+1) := by
        intro p hp
        have hpk := Finset.mem_antidiagonal.mp hp
        have nz : ¬(p.1=0 ∧ p.2=0) := by omega
        simp [term,withoutConstant,nz,hpk]
      rw [Finset.sum_congr rfl heq, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (layers (n+1) (by omega)) (pow_nonneg hr _)
  calc
    _ = ∑ p ∈ Finset.range (N+1) ×ˢ Finset.range (N+1), term p :=
      (Finset.sum_product _ _ _).symm
    _ ≤ ∑ p ∈ degrees.biUnion (fun n => Finset.antidiagonal n), term p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr _))
    _ = ∑ n ∈ degrees, ∑ p ∈ Finset.antidiagonal n, term p := Finset.sum_biUnion hdis
    _ ≤ ∑ n ∈ degrees, 2*Real.sqrt n*r^n := Finset.sum_le_sum (fun n _ => hlayer n)
    _ ≤ _ := weighted_sum_le _

theorem r_le_of_layer_bound (h : ∀ (H : ℂ × ℂ → ℂ) (b : ℕ → ℕ → ℂ),
    Normalized H → HasBidiscCoefficients H b → LayerBound b) : r ≤ bohrRadius := by
  apply le_bohrRadius_of_positiveReal (by norm_num [r])
  intro H b hH hb N
  exact finite_majorant_of_layer b (h H b hH hb) N

/-- An unconditional lower bound for the Schur-class Bohr radius, using the
kernel-verified Newman layer estimate for the actual normalized Taylor germs. -/
theorem newman_lower_bound : (3006282829 / 10000000000 : ℝ) ≤ bohrRadius :=
  r_le_of_layer_bound (fun _ _ hH hb n hn => newman_layer hH hb hn)

#print axioms newman_lower_bound

end
end BidiscBohr.NewmanSum
