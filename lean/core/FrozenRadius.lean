import FrozenLayers

namespace Bohr135.Sector
open Finset Bidisc.CoeffGram BidiscBohr.Certificate BidiscBohr.Certificate.Frozen
open Optim.BohrRadius Optim.BohrRadius.PositiveReal Bohr135.Bootstrap
open scoped ComplexOrder MatrixOrder
noncomputable section

theorem finite_rectangle_le (a : Coeff) {r : ℝ} (hr : 0≤r)
    (hs : Summable (fun n => r^n*actualMass a n)) (N : ℕ) :
    finiteMajorant (withoutConstant a) r N≤∑' n,r^n*actualMass a n := by
  let box := (range (N+1)) ×ˢ (range (N+1))
  let term (p : ℕ × ℕ) := ‖withoutConstant a p.1 p.2‖*r^(p.1+p.2)
  let grade (p : ℕ × ℕ) := p.1+p.2
  have pos (p : ℕ × ℕ) : 0≤term p := mul_nonneg (norm_nonneg _) (pow_nonneg hr _)
  have inside : ∀ p∈box, grade p∈range (2*N+1) := by
    intro p hp
    obtain ⟨hj,hk⟩ := mem_product.mp hp
    have hj' := mem_range.mp hj
    have hk' := mem_range.mp hk
    apply mem_range.mpr
    dsimp [grade]
    omega
  have hsum (n : ℕ) : (∑ p∈antidiagonal n,term p)=r^n*actualMass a n := by
    by_cases hn : n=0
    · simp [hn,term,withoutConstant,actualMass]
    rw [actualMass,if_neg hn,Fin.sum_univ_eq_sum_range (fun j => ‖a j (n-j)‖)]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum]
    apply sum_congr rfl
    intro j hj
    have h : j≤n := by have := mem_range.mp hj; omega
    have h0 : ¬(j=0 ∧ n-j=0) := by omega
    simp [term,withoutConstant,h0,Nat.add_sub_of_le h,mul_comm]
  have eqb : finiteMajorant (withoutConstant a) r N = ∑ p∈box,term p := by
    rw [show box=(range (N+1)) ×ˢ (range (N+1)) by rfl,sum_product]
    rfl
  rw [eqb,← sum_fiberwise_of_maps_to inside term]
  apply le_trans _ (hs.sum_le_tsum (range (2*N+1)) (fun n _ => mul_nonneg (pow_nonneg hr n) (actualMass_nonneg a n)))
  apply sum_le_sum
  intro n _
  rw [← hsum]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact mem_antidiagonal.mpr (mem_filter.mp hp).2
  · exact fun p _ _ => pos p

/-- The two residual and 126 mode-cube positivity tests in the submitted
integer dual imply this genuine lower bound for C59a's full bidisc radius. -/
theorem frozen_radius (hr : ∀ b, (originalResidual b).PosSemidef)
    (hc : ∀ b k, (originalCube b k).PosSemidef) : 4192/13843≤bohrRadius := by
  apply le_bohrRadius_of_positiveReal (by norm_num)
  intro H a hH ha N
  have h := frozen_total H a hH ha hr hc
  have rb : (0:ℝ)≤(baseRadiusQ:ℝ) := by norm_num [baseRadiusQ]
  simpa [baseRadiusQ] using (finite_rectangle_le a rb h.1 N).trans h.2.le

#print axioms finite_rectangle_le
#print axioms frozen_radius
end
end Bohr135.Sector
