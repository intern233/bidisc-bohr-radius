import AxisCenteredColumns
import AxisTail
import FamilyTail
namespace Bohr135.Axis
open Finset BidiscBohr.Original Optim.BohrRadius.PositiveReal
noncomputable section

def coeffLayer (θ : ℝ) (n : ℕ) : ℝ := ∑ j ∈ range (n+1), ‖coeff θ j (n-j)‖
def energyTerm (ρ θ : ℝ) (n : ℕ) : ℝ := ρ^n * coeffLayer θ n

theorem energy_layer_bound (θ : ℝ) (n : ℕ) (hn : 0<n) : coeffLayer θ n ≤ Real.sqrt n := by
  have h := newman_layer (family_normalized θ) (family_positive_germ θ) hn
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  have he : (∑ j ∈ range (n+1), ‖affineCoeff 1 2 (coeff θ) j (n-j)‖)=2*coeffLayer θ n := by
    rw [coeffLayer,mul_sum]
    apply sum_congr rfl
    intro j hj
    have h0 : ¬(j=0 ∧ n-j=0) := by omega
    simp [affineCoeff,h0]
  rw [he] at h
  linarith

theorem true_energy_tail (θ ρ : ℝ) (h₀ : 0≤ρ) (hρ : ρ≤(upperRadius:ℝ)) :
    Summable (energyTerm ρ θ) ∧
      (∑' j,energyTerm ρ θ (j+16))≤2*ρ^16*Real.sqrt 17 := by
  have maj (j : ℕ) : energyTerm ρ θ (j+16) ≤ (ρ^16*Real.sqrt 17)*(1/2:ℝ)^j := by
    have en := energy_layer_bound θ (j+16) (by omega)
    have hpow : ρ^(j+16)*Real.sqrt (j+16) ≤ (ρ^16*Real.sqrt 17)*(1/2:ℝ)^j := by
      clear en
      induction j with
      | zero =>
        simp only [Nat.zero_add,Nat.cast_ofNat,pow_zero,mul_one]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by norm_num)) (pow_nonneg h₀ _)
      | succ j ih =>
        have hnat : j.succ+16=(j+16)+1 := by omega
        rw [hnat,pow_succ,pow_succ (1/2:ℝ)]
        have hrat : ρ*3/2 ≤ 1/2 := by
          have h' : ρ ≤ 0.31 := hρ.trans (by norm_num [upperRadius])
          linarith
        have h3 : Real.sqrt (↑(j+16+1:ℕ):ℝ) ≤ (3/2:ℝ)*Real.sqrt (↑(j+16:ℕ):ℝ) := by
          apply (Real.sqrt_le_left (by positivity)).mpr
          rw [mul_pow,Real.sq_sqrt (by positivity)]
          push_cast
          nlinarith [show 0≤(j:ℝ) by positivity]
        have hp := mul_le_mul_of_nonneg_left h3 (mul_nonneg (pow_nonneg h₀ (j+16)) h₀)
        have ho := mul_le_mul_of_nonneg_left hrat (mul_nonneg (pow_nonneg h₀ (j+16)) (Real.sqrt_nonneg (↑(j+16:ℕ):ℝ)))
        have hy := mul_le_mul_of_nonneg_right ih (show (0:ℝ)≤1/2 by norm_num)
        push_cast at *
        rw [show (j:ℝ)+1+16=(j:ℝ)+16+1 by ring]
        linarith only [hp,ho,hy]
    exact (mul_le_mul_of_nonneg_left en (pow_nonneg h₀ _)).trans (by simpa using hpow)
  have nonneg (n : ℕ) : 0≤energyTerm ρ θ n := mul_nonneg (pow_nonneg h₀ _) (sum_nonneg fun _ _ => norm_nonneg _)
  have geom := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_left (ρ^16*Real.sqrt 17)
  have hs := Summable.of_nonneg_of_le (fun j => nonneg (j+16)) maj geom
  have h := hs.tsum_le_tsum maj geom
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
  norm_num at h
  exact ⟨(summable_nat_add_iff 16).mp hs,by linarith only [h]⟩

/-- The degree-15 centered energy difference and its one-sided tail give an
actual lower bound for the difference from any common maximum. -/
theorem true_reference_gap (θ θ₀ ρ M : ℝ) (h₀ : 0≤ρ) (hρ : ρ≤(upperRadius:ℝ))
    (hm : (∑' n,energyTerm ρ θ n)≤M) (hm₀ : (∑' n,energyTerm ρ θ₀ n)≤M) :
    max 0 ((∑ n ∈ range 16,(energyTerm ρ θ₀ n-energyTerm ρ θ n))-2*ρ^16*Real.sqrt 17)
      ≤ M-(∑' n,energyTerm ρ θ n) := by
  obtain ⟨hs,ht⟩ := true_energy_tail θ ρ h₀ hρ
  have hr := (true_energy_tail θ₀ ρ h₀ hρ).1
  apply max_le (sub_nonneg.mpr hm)
  have href := hr.sum_le_tsum (range 16) (fun n _ => mul_nonneg (pow_nonneg h₀ n)
    (sum_nonneg fun _ _ => norm_nonneg _))
  change ∑ n ∈ range 16, energyTerm ρ θ₀ n ≤ ∑' n, energyTerm ρ θ₀ n at href
  rw [sum_sub_distrib]
  linarith only [href,hm₀,ht,hs.sum_add_tsum_nat_add 16]

#print axioms true_energy_tail
#print axioms true_reference_gap
end
end Bohr135.Axis
