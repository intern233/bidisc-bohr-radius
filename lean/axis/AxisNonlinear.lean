import AxisRawRadius
import PolarMajorant

set_option maxHeartbeats 1200000
namespace Bohr135.Axis.Input
open Finset BidiscBohr.SupportLayers
noncomputable section
def lowerModulus (ss : Raw.LayerStats) (n : ℕ) := max 0 (storedMin ss n)

theorem lowerModulus_le (r : Row) (G : Grid) (ss : Raw.LayerStats) (hG : Valid r G)
    (hs : Raw.checkStats (rowOf r) G ss) (x : ℝ) (hx : (parameter r).Inside x) (h0 : 0≤x)
    {n j : ℕ} (hn : n≤15) (hj : j≤n) :
    lowerModulus ss n≤‖BidiscBohr.Original.coeff (2*Real.arctan x) j (n-j)‖ :=
  max_le (norm_nonneg _) ((stats_cover r G ss hG hs x hx h0 hn).2 j hj)

@[simp] private theorem ofPoint (v : ℤ) : ofI (Raw.I.point v)=Fixed.point v := rfl
@[simp] private theorem ofInv (a : Raw.I) : ofI a.inv=(ofI a).inv := rfl
@[simp] private theorem ofMinimum (a b : Raw.I) : ofI (a.minimum b)=(ofI a).minimum (ofI b) := rfl
private theorem exactPoint (v : ℤ) : (ofI (Raw.I.point v)).Inside (v:ℝ) := Fixed.point_mem v
private theorem rootPoint (v : ℕ) : (ofI (Raw.I.root (Raw.I.point v))).Inside (Real.sqrt v) := by
  have hp := Fixed.point_mem (v:ℤ)
  have h : 0≤(Fixed.point (v:ℤ)).lo := mul_nonneg (Int.natCast_nonneg _) (by decide : 0≤Fixed.S)
  simpa using Fixed.sqrt_sound (by positivity : 0≤(v:ℝ)) (Fixed.root_ok _ h h) hp

private theorem cap_contains (d : ℕ) : (ofI (Raw.cap d)).Inside (2*(d:ℝ)^2*Real.sqrt (d+1)) := by
  have h := Fixed.times_mem (exactPoint (2*(d:ℤ)^2)) (rootPoint (d+1))
  simpa [Raw.cap] using h

private theorem denpos (m : ℤ) (hm : 0<m) : 0<(Raw.factor.times ⟨m,m⟩).lo := by
  have hS : 0<Raw.I.S := by decide
  have hA : Raw.I.S≤Raw.factor.lo := by decide
  have hB : Raw.I.S≤Raw.factor.hi := by decide
  have he : (1:ℤ)*Raw.I.S ≤ m*Raw.I.S := mul_le_mul_of_nonneg_right (by omega) hS.le
  have h₁ : 1*Raw.I.S≤Raw.factor.lo*m := by nlinarith only [he,mul_le_mul_of_nonneg_right hA hm.le]
  have h₂ : 1*Raw.I.S≤Raw.factor.hi*m := by nlinarith only [he,mul_le_mul_of_nonneg_right hB hm.le]
  change 1 ≤ min (min (Raw.factor.lo*m) (Raw.factor.hi*m)) (min (Raw.factor.lo*m) (Raw.factor.hi*m)) / Raw.I.S
  exact (Int.le_ediv_iff_mul_le hS).mpr (le_min (le_min h₁ h₂) (le_min h₁ h₂))

theorem error_contains (d : ℕ) (m : ℤ) :
    (ofI (Raw.errorCoefficient d m)).Inside (nonlinearFactor (1/20000) (max 0 ((m:ℝ)/(Fixed.S:ℝ))) d) := by
  have hS : 0<(Fixed.S:ℝ) := by norm_num [Fixed.S]
  by_cases h : 0<m
  · have hm : 0<(m:ℝ)/(Fixed.S:ℝ) := div_pos (by exact_mod_cast h) hS
    have ht : (ofI Raw.tmax).Inside (1/20000) := by norm_num [Raw.tmax,ofI,Fixed.Inside,Fixed.S]
    have hf : (ofI Raw.factor).Inside (18/10) := by norm_num [Raw.factor,ofI,Fixed.Inside,Fixed.S]
    have hbase : (ofI (⟨m,m⟩:Raw.I)).Inside ((m:ℝ)/(Fixed.S:ℝ)) := by
      change (m:ℝ)≤(Fixed.S:ℝ)*((m:ℝ)/(Fixed.S:ℝ)) ∧ _≤(m:ℝ)
      rw [mul_comm (Fixed.S:ℝ),div_mul_cancel₀ _ hS.ne']; exact ⟨le_rfl,le_rfl⟩
    let den := Raw.factor.times ⟨m,m⟩
    have hd : (ofI den).Inside ((18/10)*((m:ℝ)/(Fixed.S:ℝ))) := by
      simpa only [den,ofTimes] using Fixed.times_mem hf hbase
    have hden : (ofI den).lo≤(ofI den).hi := by exact_mod_cast hd.1.trans hd.2
    have hok := Fixed.inv_ok (ofI den) (denpos m h) hden
    have quotient := Fixed.times_mem (Fixed.times_mem ht (exactPoint ((d:ℤ)^4))) (Fixed.recip_sound hok hd)
    have hh := Fixed.min_mem (cap_contains d) quotient
    rw [nonlinearFactor,max_eq_right hm.le,if_neg hm.ne',min_comm]
    simp only [Raw.errorCoefficient,h,denpos m h,decide_true,Bool.true_and,if_true]
    simpa only [ofMinimum,ofTimes,ofInv,Int.cast_pow,Int.cast_natCast,div_eq_mul_inv,den] using hh
  · have hm : (m:ℝ)/(Fixed.S:ℝ)≤0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_gt h) hS.le
    simpa [Raw.errorCoefficient,h,nonlinearFactor,max_eq_left hm] using cap_contains d

theorem nonlinear_upper (r : Row) (ss : Raw.LayerStats) (ρ : ℝ)
    (hρ₀ : (lowerRadius:ℝ)≤ρ) (hρ : ρ≤(upperRadius:ℝ))
    (hcheck : Raw.nonlinear ss≤(r.nonlinear:ℤ)) :
    nonlinearBudget (1/20000) ρ (lowerModulus ss) 10 ≤ (toQ r.nonlinear:ℝ) := by
  let f := fun j => (Raw.radiusPow (j+1)).times (Raw.errorCoefficient (j+1) (Raw.readStat ss (j+1)).min)
  have hh := sum_contains (F:=fun j=>ofI (f j)) 10 (f:=fun j=>ρ^(j+1)*nonlinearFactor (1/20000) (lowerModulus ss (j+1)) (j+1)) (by
    intro j _
    have h := Fixed.times_mem (pow_sound (radius_sound hρ₀ hρ) (j+1)) (error_contains (j+1) (Raw.readStat ss (j+1)).min)
    simpa only [f,ofTimes,ofPow,lowerModulus,storedMin] using h)
  rw [←ofSum] at hh
  have hh' := hh.2
  have h : ((Raw.sumBlocks f 10).hi:ℝ)≤(r.nonlinear:ℝ) := by exact_mod_cast hcheck
  unfold toQ
  push_cast
  change _≤(r.nonlinear:ℝ)/(Fixed.S:ℝ)
  apply (le_div_iff₀ (by norm_num [Fixed.S])).mpr
  rw [mul_comm]
  exact hh'.trans h

#print axioms nonlinear_upper
end
end Bohr135.Axis.Input
