import SignedFunctional
import CircularLower
import GlobalAnalytic
open Optim.BohrRadius Optim.BohrRadius.PositiveReal Bidisc.CoeffGram Finset
open scoped BigOperators
namespace BidiscBohr.Strict
noncomputable section

theorem bidisc_ball : unitBidisc = Metric.ball (0:ℂ × ℂ) 1 := by
  ext p
  simp [unitBidisc,Metric.mem_ball,Prod.norm_def,max_lt_iff]

theorem compact_contraction {f : ℂ × ℂ → ℂ} (hf : IsSchur f) (hn : ¬∃ c : ℂ, ‖c‖=1 ∧
    ∀ p∈unitBidisc, f p=c) :
    ∃ q : ℝ, 0<q ∧ q<1 ∧ ∀ p∈unitBidisc, ‖f (dilate (1/2) p)‖ ≤ q := by
  have hb := hf.1
  rw [bidisc_ball] at hb
  have hsub : Metric.closedBall (0:ℂ × ℂ) (1/2) ⊆ Metric.ball 0 1 := Metric.closedBall_subset_ball (by norm_num)
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall (0:ℂ × ℂ) (1/2)).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr (by norm_num)) (hb.continuousOn.norm.mono hsub)
  have hzu : z ∈ unitBidisc := bidisc_ball ▸ hsub hz
  have hz1 : ‖f z‖<1 := by
    by_contra! hh
    have e := le_antisymm (hf.2 z hzu) hh
    apply hn
    have hg : IsMaxOn (norm ∘ f) (Metric.ball (0:ℂ × ℂ) 1) z :=
      by
        intro x hx
        change ‖f x‖ ≤ ‖f z‖
        rw [e]
        exact hf.2 x (bidisc_ball ▸ hx)
    refine ⟨f z,e,fun p hp => ?_⟩
    exact Complex.eq_const_of_exists_max hb.differentiableOn (hsub hz) hg (bidisc_ball ▸ hp)
  refine ⟨(1+‖f z‖)/2,by positivity,by linarith,fun p hp => ?_⟩
  have hR (w : ℂ) (hw : ‖w‖<1) : ‖((1/2:ℝ):ℂ)*w‖≤1/2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by norm_num)]; linarith
  have hp' : dilate (1/2) p ∈ Metric.closedBall (0:ℂ × ℂ) (1/2) := by
    simpa [Metric.mem_closedBall,Prod.norm_def,dilate] using
      (show max ‖((1/2:ℝ):ℂ)*p.1‖ ‖((1/2:ℝ):ℂ)*p.2‖≤1/2 from max_le (hR _ hp.1) (hR _ hp.2))
  have hh := hm hp'
  change ‖f (dilate (1/2) p)‖ ≤ ‖f z‖ at hh
  linarith

theorem schur_coeff {f : ℂ × ℂ → ℂ} {a : Coeff} (hf : IsSchur f)
    (ha : HasBidiscCoefficients f a) (j k : ℕ) : ‖a j k‖≤4 := by
  have hz : ((0,0):ℂ × ℂ)∈unitBidisc := by simp [unitBidisc]
  by_cases h : j=0 ∧ k=0
  · rcases h with ⟨rfl,rfl⟩; rw [coefficient_zero ha]; linarith [hf.2 _ hz]
  let b : ℂ := 1/2
  let A : ℂ := 1-b*f (0,0)
  let H (p : ℂ × ℂ) := A+b*f p
  have hB : ‖b‖=(1/2:ℝ) := by norm_num [b,norm_div]
  have hH : Normalized H := by
    refine ⟨analyticOn_const.add (analyticOn_const.mul hf.1),by simp [H,A],fun p hp => ?_⟩
    have hn := norm_sub_le (f p) (f (0,0))
    have he : H p=1+b*(f p-f (0,0)) := by dsimp [H,A];ring
    rw [he,Complex.add_re,Complex.one_re]
    have hl := (abs_le.mp (Complex.abs_re_le_norm (b*(f p-f (0,0))))).1
    rw [norm_mul,hB] at hl
    linarith [hf.2 p hp,hf.2 _ hz]
  have he := CircularLower.individual_coeff _ (CircularLower.circular_of_normalized hH (affine_coefficients ha A b)) (j:=j) (k:=k) (by omega)
  simp only [affineCoeff,h,if_false,zero_add,norm_mul,hB] at he
  linarith

private theorem geom3 (N : ℕ) : (∑ j ∈ range (N+1), (2/3:ℝ)^j) ≤ 3 := by
  have hs := summable_geometric_of_lt_one (by norm_num : 0≤(2/3:ℝ)) (by norm_num)
  have hh := hs.sum_le_tsum (range (N+1)) (fun i _ => by positivity)
  rw [tsum_geometric_of_lt_one (by norm_num : 0≤(2/3:ℝ)) (by norm_num)] at hh
  norm_num at hh
  exact hh

theorem powers_small {f : ℂ × ℂ → ℂ} (hf : IsSchur f) {q r : ℝ} (hq : 0<q)
    (hqf : ∀ p∈unitBidisc, ‖f (dilate (1/2) p)‖≤q) (hr : 0≤r) (hr' : r≤1/3)
    (n N : ℕ) {a : Coeff} (ha : HasBidiscCoefficients (fun p => f p ^n) a) :
    finiteMajorant a r N ≤ 36*q^n := by
  let t : ℂ := ((q^n:ℝ):ℂ)⁻¹
  have ht : ‖t‖=(q^n)⁻¹ := by simp [t,Complex.norm_real,abs_of_pos hq]
  have hD := dilate_coefficients ha (ρ:=1/2) (by norm_num) (by norm_num)
  have hm : Set.MapsTo (dilate (1/2)) unitBidisc unitBidisc := by
    intro p hp
    constructor <;> dsimp [dilate] <;> rw [norm_mul] <;> norm_num <;> linarith [hp.1,hp.2]
  have hA : AnalyticOn ℂ (dilate (1/2)) unitBidisc := by
    apply AnalyticOn.prod <;> apply AnalyticOn.mul analyticOn_const <;> first | exact analyticOn_fst | exact analyticOn_snd
  have hs : IsSchur (fun p => t*(f (dilate (1/2) p))^n) := by
    refine ⟨analyticOn_const.mul ((hf.1.comp hA hm).pow n),fun p hp => ?_⟩
    rw [norm_mul,ht,norm_pow,inv_mul_le_one₀ (pow_pos hq _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hqf p hp) n
  have he (j k : ℕ) : ‖a j k‖*(1/2:ℝ)^(j+k) ≤ 4*q^n := by
    have hb := schur_coeff hs (germ_scale hD t) j k
    simp only [dilateCoeff,norm_mul,norm_pow,ht,Complex.norm_real,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)] at hb
    rw [← div_eq_inv_mul,div_le_iff₀ (pow_pos hq _)] at hb
    simpa [mul_comm] using hb
  have term (j k : ℕ) : ‖a j k‖*r^(j+k) ≤ (4*q^n)*(2/3:ℝ)^j*(2/3:ℝ)^k := by
    calc
      _ ≤ ‖a j k‖ * (1/3:ℝ)^(j+k) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hr' _) (norm_nonneg _)
      _ = (‖a j k‖*(1/2:ℝ)^(j+k))*(2/3:ℝ)^(j+k) := by rw [mul_assoc,← mul_pow];norm_num
      _ ≤ (4*q^n)*(2/3:ℝ)^(j+k) := mul_le_mul_of_nonneg_right (he j k) (by positivity)
      _ = _ := by rw [pow_add];ring
  apply le_trans (Finset.sum_le_sum (s:=range (N+1)) (fun j _ => Finset.sum_le_sum (s:=range (N+1)) (fun k _ => term j k)))
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul,← Finset.mul_sum]
  calc
    _ ≤ (4*q^n)*3*3 := mul_le_mul (mul_le_mul_of_nonneg_left (geom3 N) (by positivity)) (geom3 N) (by positivity) (by positivity)
    _ = _ := by ring

end
end BidiscBohr.Strict
