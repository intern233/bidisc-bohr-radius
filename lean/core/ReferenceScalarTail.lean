import TransferTailConsequences

/-! Direct truncation of the actual signed support functional at degree 12. -/
open Matrix Finset Optim.BohrRadius
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace BidiscBohr.SupportLayers
noncomputable section

private theorem Kstep (r : ℝ) (hr : 0 ≤ r) (hR : r ≤ (Support.R:ℝ)) (n : ℕ) (hn : 13 ≤ n) :
    Support.Kterm r (n+1) ≤ (366/1000:ℝ)*Support.Kterm r n := by
  have hd : (13:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n:ℝ)+1 ≤ (14/13)*(n:ℝ) := by linarith
  have h2 : Real.sqrt ((n:ℝ)+1+1) ≤ (26/25)*Real.sqrt ((n:ℝ)+1) := by
    apply (Real.sqrt_le_left (by positivity)).2
    rw [mul_pow,Real.sq_sqrt (by positivity)]; nlinarith
  have h3 : (14/13:ℝ)^2*(26/25)*r ≤ 366/1000 := by
    have hR' : r ≤ 30282530/100000000 := by simpa only [Support.R,Rat.cast_div,Rat.cast_ofNat] using hR
    linarith
  unfold Support.Kterm
  push_cast
  rw [pow_succ r]
  calc
    _ ≤ ((14/13)*(n:ℝ))^2*((26/25)*Real.sqrt ((n:ℝ)+1))*(r^n*r) := by gcongr
    _ = ((14/13:ℝ)^2*(26/25)*r)*((n:ℝ)^2*Real.sqrt ((n:ℝ)+1)*r^n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)

theorem sum_K_after_twelve {r : ℝ} (hr : 0 ≤ r) (hR : r ≤ (Support.R:ℝ)) :
    Summable (fun j : ℕ => Support.Kterm r (j+13)) ∧
    (∑' j : ℕ, Support.Kterm r (j+13)) < 18/100000 := by
  let B : ℝ := 169*(3742/1000)*(30282530/100000000)^13
  have hstart : Support.Kterm r 13 ≤ B := by
    have hs : Real.sqrt (13+1:ℝ) ≤ 3742/1000 := by
      apply (Real.sqrt_le_left (by norm_num)).2; norm_num
    have hR' : r ≤ 30282530/100000000 := by simpa only [Support.R,Rat.cast_div,Rat.cast_ofNat] using hR
    change (13:ℝ)^2*Real.sqrt (13+1)*r^13 ≤ _
    rw [show (13:ℝ)^2=169 by norm_num]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num))
      (pow_le_pow_left₀ hr hR' 13) (pow_nonneg hr _) (by positivity)
  have hmajor (j : ℕ) : Support.Kterm r (j+13) ≤ B*(366/1000)^j := by
    induction j with
    | zero => simpa using hstart
    | succ j ih =>
      calc
        _ ≤ (366/1000)*Support.Kterm r (j+13) := Kstep r hr hR _ (by omega)
        _ ≤ (366/1000)*(B*(366/1000)^j) := by gcongr
        _ = _ := by rw [pow_succ]; ring
  have hg := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (366/1000:ℝ)) (by norm_num)).mul_left B
  have hs := Summable.of_nonneg_of_le (fun j => by unfold Support.Kterm; positivity) hmajor hg
  refine ⟨hs,(hs.tsum_le_tsum hmajor hg).trans_lt ?_⟩
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num [B]

def signedLayer (a phase : ℕ → ℕ → ℂ) (d : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal d, (phase p.1 p.2 * a p.1 p.2).re

theorem signedLayer_le (a phase : ℕ → ℕ → ℂ) {r : ℝ}
    (hphase : ∀ j k, ‖phase j k‖ ≤ r^(j+k)) (d : ℕ) :
    ‖signedLayer a phase d‖ ≤ weightedMass a r d := by
  unfold signedLayer weightedMass
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro p hp
  change |(phase p.1 p.2 * a p.1 p.2).re| ≤ _
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,mul_comm ‖a p.1 p.2‖]
  exact mul_le_mul_of_nonneg_right ((mem_antidiagonal.mp hp) ▸ hphase p.1 p.2) (norm_nonneg _)

theorem truncation_bound {s m : ℕ → ℝ} (hm : Summable m)
    (hb : ∀ d, ‖s d‖ ≤ m d) (N : ℕ) :
    Summable s ∧ |(∑' d,s d) - ∑ d ∈ range N, s d| ≤ ∑' j,m (j+N) := by
  have hs : Summable s := Summable.of_norm_bounded hm hb
  have hn : Summable (fun j => ‖s (j+N)‖) := (summable_nat_add_iff N).mpr hs.norm
  have htail : Summable (fun j => m (j+N)) := (summable_nat_add_iff N).mpr hm
  have h : (∑' d,s d) - ∑ d ∈ range N,s d = ∑' j, s (j+N) := by
    linarith only [hs.sum_add_tsum_nat_add N]
  refine ⟨hs,?_⟩
  rw [h]
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum (fun j => hb (j+N)) htail)

/-- The same F, U and v appear in both the true scalar product and its truncated support. -/
theorem actual_signed_tail (U : Mat) (hU : ‖U‖ ≤ 1) (v : State) (hv : ‖v‖ ≤ 1)
    {F : ℂ × ℂ → Mat} (hF : AnalyticOn ℂ F unitBidisc)
    (hp : ∀ p ∈ unitBidisc, (F p + star (F p)).PosSemidef)
    (hc : (F (0,0)).PosSemidef) {a : ℕ → ℕ → ℂ}
    (ha : HasBidiscCoefficients (bidiscProduct U v F) a)
    {r : ℝ} (hr : 0 ≤ r) (hR : r ≤ (Support.R:ℝ))
    (phase : ℕ → ℕ → ℂ) (hphase : ∀ j k, ‖phase j k‖ ≤ r^(j+k)) :
    let t := 2*(F (0,0)).trace.re
    Summable (signedLayer a phase) ∧
    (∑' j : ℕ, weightedMass a r (j+13)) ≤ t*(18/100000) ∧
    |(∑' d, signedLayer a phase d)-(∑ d ∈ range 13, signedLayer a phase d)| ≤ t*(18/100000) := by
  let t := 2*(F (0,0)).trace.re
  have ht : 0 ≤ t := mul_nonneg (by norm_num) ((norm_nonneg _).trans (psd_norm_le_trace hc))
  have hw := weighted_tail U hU v hv hF hp hc ha hr hR 13
  have hs := truncation_bound hw.1 (signedLayer_le a phase hphase) 13
  have hnum : t * (∑' j : ℕ, Support.Kterm r (j+13)) ≤ t*(18/100000) :=
    mul_le_mul_of_nonneg_left (sum_K_after_twelve hr hR).2.le ht
  have hbound := hw.2.1.trans hnum
  exact ⟨hs.1, hbound, hs.2.trans hbound⟩

#print axioms sum_K_after_twelve
#print axioms actual_signed_tail
end
end BidiscBohr.SupportLayers
