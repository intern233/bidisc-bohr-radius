import PowerDecay
import Milestones

open Optim.BohrRadius Optim.BohrRadius.PositiveReal Bidisc.CoeffGram Finset
open scoped BigOperators ComplexConjugate
namespace BidiscBohr.Strict
noncomputable section

private theorem has_coefficients {f : ℂ × ℂ → ℂ} (hf : AnalyticOn ℂ f unitBidisc) :
    ∃ a : Coeff, HasBidiscCoefficients f a := by
  have hz : ((0,0):ℂ × ℂ)∈unitBidisc := by simp [unitBidisc]
  have ho : IsOpen unitBidisc := by rw [bidisc_ball]; exact Metric.isOpen_ball
  obtain ⟨a,r,hr,hr1,he⟩ := Bidisc.FeatureGerm.exists_coefficients ((hf.analyticAt (ho.mem_nhds hz)))
  refine ⟨a,r,hr,hr1,fun z w hz hw => ?_⟩
  apply (he z w hz hw).congr_fun
  intro i
  simp [smul_eq_mul];ring

private theorem iterates {f : ℂ × ℂ → ℂ} {a ω : Coeff} {r : ℝ} (hr : 0≤r)
    (hAdm : IsBohrAdmissible r) (hω : ∀ j k, ‖ω j k‖=1) (h0 : ω 0 0=1)
    (hf : IsSchur f) (ha : HasBidiscCoefficients f a) (N n : ℕ) (b : Coeff)
    (hb : HasBidiscCoefficients (fun p => f p ^ (2^n)) b) :
    1-(signed ω r N b).re≤4^n*(1-(signed ω r N a).re) := by
  induction n generalizing b with
  | zero =>
    simpa [(coefficients_unique (by simpa using hb) ha)] using (le_refl (1-(signed ω r N a).re))
  | succ n ih =>
    obtain ⟨c,hc⟩ := has_coefficients (hf.1.pow (2^n))
    have hg : IsSchur (fun p => f p^(2^n)) := ⟨hf.1.pow _,fun p hp => by
      rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (hf.2 p hp)⟩
    have h2 : HasBidiscCoefficients (fun p => (f p^(2^n))^2) b := by
      simpa only [pow_succ (2:ℕ) n,pow_mul] using hb
    have h := square_functional hr hAdm hω h0 hg hc h2 N
    have hi := ih c hc
    rw [pow_succ]; linarith

private theorem phase_mul (z : ℂ) : conj (supportPhase z) * z = (‖z‖:ℂ) := by
  simpa using congrArg (starRingEnd ℂ) (supportPhase_properties z).2

private theorem real_phase (x : ℝ) (hx : 0≤x) : supportPhase (x:ℂ)=1 := by
  by_cases h : x=0
  · simp [h,supportPhase]
  · simp [supportPhase,h,Complex.norm_real,abs_of_nonneg hx]

/-- Every non-unimodular-constant Schur function has a positive strictness
margin, uniform across all rectangular partial Bohr sums at an admissible
radius up to 1/3. The margin may depend on the function. -/
theorem strict_rectangles {f : ℂ × ℂ → ℂ} {a : Coeff} {r : ℝ} (hr : 0≤r)
    (hr' : r≤1/3) (hAdm : IsBohrAdmissible r) (hf : IsSchur f) (ha : HasBidiscCoefficients f a)
    (hn : ¬∃ c : ℂ, ‖c‖=1 ∧ ∀ p∈unitBidisc, f p=c) :
    ∃ ε : ℝ, 0<ε ∧ ∀ N, finiteMajorant a r N ≤ 1-ε := by
  let u := conj (supportPhase (a 0 0))
  have hu : ‖u‖=1 := by simpa [u] using (supportPhase_properties (a 0 0)).1
  let g (p : ℂ × ℂ) := u*f p
  let b (j k : ℕ) := u*a j k
  have hg : IsSchur g := ⟨analyticOn_const.mul hf.1,fun p hp => by simpa [g,norm_mul,hu] using hf.2 p hp⟩
  have hb : HasBidiscCoefficients g b := germ_scale ha u
  have hgn : ¬∃ c : ℂ, ‖c‖=1 ∧ ∀ p∈unitBidisc, g p=c := by
    rintro ⟨c,hc,h⟩;apply hn
    refine ⟨u⁻¹*c,by simp [norm_mul,norm_inv,hu,hc],fun p hp => ?_⟩
    rw [← h p hp];dsimp only [g];field_simp [show u≠0 from norm_ne_zero_iff.mp (hu ▸ one_ne_zero)]
  let ω (j k : ℕ) := conj (supportPhase (b j k))
  have huw (j k : ℕ) : ‖ω j k‖=1 := by simpa [ω] using (supportPhase_properties (b j k)).1
  have h0 : ω 0 0=1 := by
    have he : b 0 0 = (‖a 0 0‖:ℂ) := phase_mul _
    simp only [ω,he,real_phase _ (norm_nonneg _),map_one]
  have ha' (N : ℕ) : signed ω r N b=(finiteMajorant a r N:ℂ) := by
    unfold signed finiteMajorant
    push_cast
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro k _
    rw [show ω j k*b j k=(‖b j k‖:ℂ) from phase_mul _]
    simp [b,norm_mul,hu]
  obtain ⟨q,hq,hq1,hqg⟩ := compact_contraction hg hgn
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (by norm_num : 0<(1/72:ℝ)) hq1
  have he : q^(2^k) ≤ q^k := pow_le_pow_of_le_one hq.le hq1.le k.lt_two_pow_self.le
  obtain ⟨c,hc⟩ := has_coefficients (hg.1.pow (2^k))
  refine ⟨(1/2:ℝ)/(4^k),by positivity,fun N => ?_⟩
  have hm := powers_small hg hq hqg hr hr' (2^k) N hc
  have hc' := (Complex.re_le_norm _).trans ((signed_le_majorant ω huw r hr N c).trans hm)
  have hi := iterates hr hAdm huw h0 hg hb N k c hc
  rw [ha',Complex.ofReal_re] at hi
  have hp : 0<(4:ℝ)^k := by positivity
  have hd : (1/2:ℝ)/(4^k) ≤ 1-finiteMajorant a r N := (div_le_iff₀ hp).mpr (by nlinarith)
  linarith

open BidiscBohr.Original

theorem equality_at_admissible {f : ℂ × ℂ → ℂ} {a : Coeff} {r : ℝ} (hr : 0≤r)
    (hr' : r≤1/3) (hadm : IsBohrAdmissible r) (hf : IsSchur f) (ha : HasBidiscCoefficients f a) :
    (∑' i, weight a r i)=1 ↔ ∃ c : ℂ, ‖c‖=1 ∧ ∀ p∈unitBidisc, f p=c := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨ε,hε,hm⟩ := strict_rectangles hr hr' hadm hf ha hn
    have hs := ((admissible_iff_series hr).mp hadm f a hf ha).1
    have bound (s : Finset (ℕ × ℕ)) : ∑ i ∈ s, weight a r i ≤ 1-ε := by
      let N := s.sup fun i => max i.1 i.2
      have hsub : s ⊆ range (N+1) ×ˢ range (N+1) := by
        intro i hi
        have hm : max i.1 i.2 ≤ N := Finset.le_sup (f:= fun i : ℕ × ℕ => max i.1 i.2) hi
        exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
      calc
        _ ≤ ∑ i ∈ range (N+1) ×ˢ range (N+1), weight a r i :=
          sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => weight_nonneg _ hr i)
        _ = finiteMajorant a r N := Finset.sum_product _ _ _
        _ ≤ _ := hm N
    have hlt := hs.tsum_le_of_sum_le bound
    linarith
  · rintro ⟨c,hc,h⟩
    have ea := coefficients_unique (germ_congr ha h) (germ_const c)
    rw [ea]
    have he (i : ℕ × ℕ) : weight (constCoeff c) r i = if i=(0,0) then 1 else 0 := by
      rcases i with ⟨i,j⟩
      cases i <;> cases j <;> simp [weight,constCoeff,hc]
    simp_rw [he]
    exact tsum_ite_eq _ _

/-- Equality in the original bidisc Bohr inequality at the true radius is
attained exactly by unimodular constants, without a model-radius hypothesis. -/
theorem original_equality_iff {f : ℂ × ℂ → ℂ} {a : Coeff} (hf : IsSchur f)
    (ha : HasBidiscCoefficients f a) : (∑' i, weight a bohrRadius i)=1 ↔
    ∃ c : ℂ, ‖c‖=1 ∧ ∀ p∈unitBidisc, f p=c := by
  have h := BidiscBohr.verified_radius_results
  have hh : hi < 1/3 := by norm_num [hi,lowerNumerator]
  exact equality_at_admissible (by linarith [h.1]) (h.2.1.trans hh).le radius_is_admissible hf ha

#print axioms original_equality_iff

end
end BidiscBohr.Strict
