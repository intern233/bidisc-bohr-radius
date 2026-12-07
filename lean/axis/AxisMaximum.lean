import AxisEnergy
import Mathlib.Topology.Algebra.InfiniteSum.Real
namespace Bohr135.Axis
open Finset BidiscBohr.Original
noncomputable section

theorem phi_as_energy (θ ρ : ℝ) (hr : 0≤ρ) (hu : ρ≤(upperRadius:ℝ)) :
    phi ρ θ=2*∑' n,energyTerm ρ θ n := by
  let f := weight (coeff θ) ρ
  let F (p : (n : ℕ) × ↥(antidiagonal n)) := f p.2.val
  have hm (n : ℕ) : (∑' p : ↥(antidiagonal n), f p.val)=energyTerm ρ θ n := by
    rw [tsum_fintype]
    simp only [Finset.sum_coe_sort,Finset.sum_attach]
    unfold energyTerm coeffLayer
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum]
    apply sum_congr rfl
    intro j hj
    have he : j+(n-j)=n := by have := mem_range.mp hj; omega
    simp [f,weight,he,mul_comm]
  have hf : Summable F := by
    apply (summable_sigma_of_nonneg (fun p => mul_nonneg (norm_nonneg _) (pow_nonneg hr _))).mpr
    refine ⟨fun j => (hasSum_fintype _).summable,?_⟩
    change Summable (fun n => ∑' p : ↥(antidiagonal n), f p.val)
    simpa only [hm] using (true_energy_tail θ ρ hr hu).1
  have hs := hf.tsum_sigma' (fun n => (hasSum_fintype _).summable)
  change (∑' i : (n : ℕ) × ↥(antidiagonal n), f i.2.val)=_ at hs
  simp only [F,hm] at hs
  unfold phi
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq f]
  exact congrArg (fun a : ℝ => 2*a) hs

theorem energy_le_max (θ ρ : ℝ) (ha : θ∈angles) (hr : 0≤ρ) (hu : ρ≤(upperRadius:ℝ)) :
    (∑' n,energyTerm ρ θ n)≤familyMaximum ρ/2 := by
  have bound (s : ℝ) : phi ρ s ≤ 2*(216/100) := by
    have h : ∀ n,energyTerm ρ s n≤energy ρ n := by
      intro n
      by_cases hn : n=0
      · simp [hn,energyTerm,energy,coeffLayer]
      have h1 : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
      have hn2 : 1≤(n:ℝ)^2 := by nlinarith
      have hh := energy_layer_bound s n (by omega)
      have hq := Real.sqrt_le_sqrt (show (n:ℝ)≤n+1 by linarith)
      have h2 := mul_le_mul_of_nonneg_right hn2 (Real.sqrt_nonneg ((n:ℝ)+1))
      unfold energyTerm energy
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr n)
      linarith only [hh,hq,h2]
    rw [phi_as_energy s ρ hr hu]
    have hc := (true_energy_tail s ρ hr hu).1.tsum_le_tsum h (actual_energy_sum hr hu).1
    linarith only [hc,(actual_energy_sum hr hu).2]
  have hmax : phi ρ θ≤familyMaximum ρ := le_csSup
    (show BddAbove (phi ρ '' angles) from ⟨_,fun _ ⟨s,_,hs⟩ => hs ▸ bound s⟩) ⟨θ,ha,rfl⟩
  rw [phi_as_energy θ ρ hr hu] at hmax
  linarith

#print axioms energy_le_max
end
end Bohr135.Axis
