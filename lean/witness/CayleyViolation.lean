import CayleyWitness
import FamilyPositive
import GermCalc

namespace BidiscBohr.Witness
open Optim.BohrRadius Optim.BohrRadius.PositiveReal Bidisc.CoeffGram
open Finset
noncomputable section

private theorem has_coefficients {f : ℂ × ℂ → ℂ} (hf : AnalyticOn ℂ f unitBidisc) :
    ∃ a : Coeff, HasBidiscCoefficients f a := by
  have hz : ((0,0):ℂ × ℂ)∈unitBidisc := by simp [unitBidisc]
  have ho : IsOpen unitBidisc := by rw [Strict.bidisc_ball]; exact Metric.isOpen_ball
  obtain ⟨a,r,hr,hr1,he⟩ := Bidisc.FeatureGerm.exists_coefficients (hf.analyticAt (ho.mem_nhds hz))
  refine ⟨a,r,hr,hr1,fun z w hz hw => ?_⟩
  apply (he z w hz hw).congr_fun
  intro i
  simp [smul_eq_mul];ring

private theorem majorant_difference (a b : Coeff) {r : ℝ} (hr : 0≤r) (N : ℕ) :
    finiteMajorant (withoutConstant a) r N ≤
    finiteMajorant (withoutConstant b) r N+finiteMajorant (withoutConstant (fun j k => b j k-a j k)) r N := by
  unfold finiteMajorant
  rw [←sum_add_distrib]
  apply sum_le_sum;intro j _
  rw [←sum_add_distrib]
  apply sum_le_sum; intro k _
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
  by_cases h : j=0 ∧ k=0
  · simp [withoutConstant,h]
  · simp only [withoutConstant,if_neg h]
    have e := norm_sub_le (b j k) (b j k-a j k)
    simpa using e

theorem actual_violation {H : ℂ × ℂ → ℂ} {a : Coeff} (hH : Normalized H) (ha : HasBidiscCoefficients H a)
    {r S : ℝ} (hr : 0≤r) (hr' : r≤1/3) (hS : 1<S)
    (N : ℕ) (hN : 1+48/S < finiteMajorant (withoutConstant a) r N) :
    ∃ b : Coeff, IsSchur (scaledSchur S H) ∧ HasBidiscCoefficients (scaledSchur S H) b ∧
      1 < finiteMajorant b r N := by
  let f := scaledSchur S H
  have hSp : 0<S := zero_lt_one.trans hS
  have hf : IsSchur f := scaled_schur hH hSp
  obtain ⟨b,hb⟩ := has_coefficients hf.1
  let A : ℂ := ((S+1)/2:ℝ)
  let B : ℝ := (S+1)/2
  let c := affineCoeff A (-A) b
  have dg : HasBidiscCoefficients (corrected S H) c := by
    apply germ_congr (affine_coefficients hb A (-A))
    intro p hp
    have ne := norm_pos_iff.mp (hSp.trans_le (denominator_bound (S:=S) hH p hp))
    dsimp only [A,f,scaledSchur,corrected]
    push_cast;field_simp [ne];ring
  have hn (p : ℂ × ℂ) (hp : p∈unitBidisc) : (S:ℂ)+H p≠0 :=
    norm_pos_iff.mp (hSp.trans_le (denominator_bound hH p hp))
  have hc : AnalyticOn ℂ (corrected S H) unitBidisc :=
    (analyticOn_const.mul hH.1).div (analyticOn_const.add hH.1) hn
  have ed : HasBidiscCoefficients (fun p => corrected S H p-H p) (fun j k => c j k-a j k) := by
    have hh := germ_add dg (germ_scale ha (-1))
    simpa only [neg_one_mul,← sub_eq_add_neg] using hh
  have err := nonconstant_half_estimate (hc.sub hH.1) ed (C:=6/S) (by positivity)
    (fun _ hp => corrected_error hH hSp hp) hr hr' N
  have hval := majorant_difference a c hr N
  have h8 : 8*(6/S)=48/S := by ring
  have hcg : 1<finiteMajorant (withoutConstant c) r N := by linarith only [hN,err,hval,h8]
  rw [show c=affineCoeff A (-A) b by rfl,nonconstant_affine] at hcg
  have hcA : ‖-A‖=B := by
    rw [norm_neg,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  rw [hcA] at hcg
  have b₀ : b 0 0=((S-1)/(S+1):ℝ) := by
    rw [coefficient_zero hb]
    dsimp only [f,scaledSchur]
    rw [hH.2.1];push_cast;rfl
  have nzero : ‖b 0 0‖=(S-1)/(S+1) := by rw [b₀,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine ⟨b,hf,hb,?_⟩
  rw [split_constant,nzero]
  have hs : 0<S+1 := by positivity
  have v : 2/(S+1) < finiteMajorant (withoutConstant b) r N := by
    apply (div_lt_iff₀ hs).2
    dsimp [B] at hcg
    linarith only [hcg]
  have e : (S-1)/(S+1)+2/(S+1)=1 := by field_simp;ring
  linarith only [e,v]

#print axioms actual_violation
end
end BidiscBohr.Witness
