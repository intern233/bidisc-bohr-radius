import CayleyNormalized
import PowerDecay
import RadialDensity
import Mathlib.Analysis.Complex.Schwarz

namespace BidiscBohr.Witness
open Optim.BohrRadius Optim.BohrRadius.PositiveReal Bidisc.Agler Bidisc.CoeffGram
open BidiscBohr.Support Finset MeasureTheory AddCircle
open scoped BigOperators
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

def scaledSchur (S : ℝ) (H : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ := ((S:ℂ)-H p)/((S:ℂ)+H p)
def corrected (S : ℝ) (H : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ := ((S:ℂ)+1)*H p/((S:ℂ)+H p)

theorem denominator_bound {H : ℂ × ℂ → ℂ} (hH : Normalized H) {S : ℝ} (p : ℂ × ℂ) (hp : p∈unitBidisc) :
    S ≤ ‖(S:ℂ)+H p‖ := by
  have q := Complex.re_le_norm ((S:ℂ)+H p)
  simp only [Complex.add_re,Complex.ofReal_re] at q
  linarith only [hH.2.2 p hp,q]

theorem scaled_schur {H : ℂ × ℂ → ℂ} (hH : Normalized H) {S : ℝ} (hS : 0<S) :
    IsSchur (scaledSchur S H) := by
  have ne (p : ℂ × ℂ) (hp : p∈unitBidisc) : (S:ℂ)+H p≠0 := norm_pos_iff.mp (hS.trans_le (denominator_bound hH p hp))
  refine ⟨(analyticOn_const.sub hH.1).div (analyticOn_const.add hH.1) ne,?_⟩
  intro p hp
  rw [scaledSchur,norm_div,div_le_one (norm_pos_iff.mpr (ne p hp))]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im]
  nlinarith only [mul_nonneg hS.le (hH.2.2 p hp)]

theorem normalized_half {H : ℂ × ℂ → ℂ} (hH : Normalized H)
    {p : ℂ × ℂ} (hp : ‖p‖≤1/2) : ‖H p-1‖≤2 ∧ ‖H p‖≤3 := by
  have sch := cayley_isSchur hH
  have h0 : schurTransform H 0=0 := by
    change (H (0,0)-1)/(H (0,0)+1)=0
    rw [hH.2.1]; norm_num
  have ball := Strict.bidisc_ball
  have diff := sch.1.differentiableOn
  rw [ball] at diff
  have hm : Set.MapsTo (schurTransform H) (Metric.ball 0 1) (Metric.closedBall 0 1) := by
    intro z hz
    exact mem_closedBall_zero_iff.mpr (sch.2 z (ball ▸ hz))
  have pp : p∈unitBidisc := by rw [ball]; exact mem_ball_zero_iff.mpr (by linarith)
  have h := (Complex.norm_le_norm_of_mapsTo_ball diff hm h0 (by linarith : ‖p‖<1)).trans hp
  rw [schurTransform,norm_div,div_le_iff₀ (norm_pos_iff.mpr (plus_one_ne_zero hH ⟨p,pp⟩))] at h
  have ht : ‖H p+1‖ ≤ ‖H p-1‖+2 := by
    rw [show H p+1=(H p-1)+2 by ring]
    simpa using (norm_add_le (H p-1) 2)
  have hv : ‖H p‖ ≤ ‖H p-1‖+1 := by
    simpa using (norm_add_le (H p-1) 1)
  constructor <;> linarith only [h,ht,hv]

theorem corrected_error {H : ℂ × ℂ → ℂ} (hH : Normalized H) {S : ℝ} (hS : 0<S)
    {p : ℂ × ℂ} (hp : ‖p‖≤1/2) : ‖corrected S H p-H p‖≤6/S := by
  have pp : p∈unitBidisc := by rw [Strict.bidisc_ball]; exact mem_ball_zero_iff.mpr (by linarith)
  have den := denominator_bound (S:=S) hH p pp
  have he := normalized_half hH hp
  have eqn : corrected S H p-H p=H p*(1-H p)/((S:ℂ)+H p) := by
    unfold corrected
    field_simp [norm_pos_iff.mp (hS.trans_le den)]
    ring
  rw [eqn,norm_div,norm_mul,norm_sub_rev]
  exact div_le_div₀ (by norm_num) (by linarith only [mul_le_mul he.2 he.1 (norm_nonneg _) (by norm_num)]) hS den

/-- The two-variable Cauchy estimate at radius one half, applied directly to
the Taylor germ on the whole boundary torus. -/
theorem half_coefficient {f : ℂ × ℂ → ℂ} {a : Coeff} (hf : AnalyticOn ℂ f unitBidisc)
    (ha : HasBidiscCoefficients f a) {C : ℝ} (hb : ∀ p : ℂ × ℂ, ‖p‖≤1/2 → ‖f p‖≤C) (j k : ℕ) :
    ‖a j k‖*(1/2:ℝ)^(j+k)≤C := by
  have hv := radial_series (T:=1) hf ha (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)
  have he := analytic_coefficient (T:=1) _ hv.1 (j,k)
  simp only [hv.2] at he
  have lim : ‖∫ x : Torus 1, character (-(j:ℤ)) (-(k:ℤ)) x * f (radialPoint (1/2) x) ∂probability 1‖ ≤ C := by
    calc
      _ ≤ C*(probability 1).real Set.univ := by
        apply norm_integral_le_of_norm_le_const
        filter_upwards with x
        rw [norm_mul,char_norm,one_mul]
        apply hb
        change max ‖((1/2:ℝ):ℂ)*fourier 1 x.1‖ ‖((1/2:ℝ):ℂ)*fourier 1 x.2‖≤1/2
        rw [norm_mul,norm_mul,show ‖fourier (1:ℤ) x.1‖=1 from Circle.norm_coe _,show ‖fourier (1:ℤ) x.2‖=1 from Circle.norm_coe _]
        norm_num
      _ = C := by simp

  rw [he] at lim
  simpa [radialCoeff,norm_mul,norm_pow] using lim

private theorem geom_three (N : ℕ) : (∑ j ∈ range (N+1), (2/3:ℝ)^j) ≤ 3 := by
  have hs := summable_geometric_of_lt_one (by norm_num : 0≤(2/3:ℝ)) (by norm_num)
  have hh := hs.sum_le_tsum (range (N+1)) (fun i _ => by positivity)
  rw [tsum_geometric_of_lt_one (by norm_num : 0≤(2/3:ℝ)) (by norm_num)] at hh
  norm_num at hh
  exact hh

theorem nonconstant_half_estimate {f : ℂ × ℂ → ℂ} {a : Coeff} (hf : AnalyticOn ℂ f unitBidisc)
    (ha : HasBidiscCoefficients f a) {C : ℝ} (hC : 0≤C) (hb : ∀ p : ℂ × ℂ, ‖p‖≤1/2 → ‖f p‖≤C)
    {r : ℝ} (hr : 0≤r) (hr' : r≤1/3) (N : ℕ) : finiteMajorant (withoutConstant a) r N≤8*C := by
  let b : Coeff := fun j k => if j=0 ∧ k=0 then (C:ℂ) else a j k
  have eqn : withoutConstant b=withoutConstant a := by
    funext j k
    by_cases h : j=0 ∧ k=0 <;> simp [withoutConstant,b,h]
  have he (j k : ℕ) : ‖b j k‖*(1/2:ℝ)^(j+k)≤C := by
    by_cases h : j=0 ∧ k=0
    · rcases h with ⟨rfl,rfl⟩; simp [b,Complex.norm_real,abs_of_nonneg hC]
    · simpa [b,h] using half_coefficient hf ha hb j k
  have term (j k : ℕ) : ‖b j k‖*r^(j+k)≤C*(2/3:ℝ)^j*(2/3:ℝ)^k := by
    calc
      _ ≤ ‖b j k‖*(1/3:ℝ)^(j+k) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hr' _) (norm_nonneg _)
      _ = (‖b j k‖*(1/2:ℝ)^(j+k))*(2/3:ℝ)^(j+k) := by rw [mul_assoc,← mul_pow];norm_num
      _ ≤ C*(2/3:ℝ)^(j+k) := mul_le_mul_of_nonneg_right (he j k) (by positivity)
      _ = _ := by rw [pow_add];ring
  have total : finiteMajorant b r N ≤ 9*C := by
    apply le_trans (Finset.sum_le_sum (s:=range (N+1)) (fun j _ => Finset.sum_le_sum (s:=range (N+1)) (fun k _ => term j k)))
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul,← Finset.mul_sum]
    calc
      _ ≤ C*3*3 := mul_le_mul (mul_le_mul_of_nonneg_left (geom_three N) hC) (geom_three N) (by positivity) (by positivity)
      _ = _ := by ring
  have h := split_constant b r N
  rw [eqn] at h
  simp only [b,if_true,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC,true_and] at h
  linarith only [total,h]

#print axioms scaled_schur
#print axioms corrected_error
#print axioms nonconstant_half_estimate
end
end BidiscBohr.Witness
