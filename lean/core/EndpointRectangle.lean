import EndpointDepth
import FamilyPositive

namespace BidiscBohr.Witness
open BidiscBohr.Anchor Original Optim.BohrRadius Optim.BohrRadius.PositiveReal Finset
noncomputable section

theorem triangle_le_rectangle (f : ℕ × ℕ → ℝ) (hf : ∀ p,0≤f p) (N : ℕ) :
    (∑ n ∈ range (N+1), ∑ j ∈ range (n+1), f (j,n-j)) ≤
    ∑ j ∈ range (N+1), ∑ k ∈ range (N+1), f (j,k) := by
  let box := range (N+1) ×ˢ range (N+1)
  let grade (p : ℕ×ℕ) := p.1+p.2
  let tri := box.filter (fun p => grade p ≤ N)
  have inside : ∀ p∈tri, grade p∈range (N+1) := by
    intro p hp
    exact mem_range_succ_iff.mpr (mem_filter.mp hp).2
  have fiber (n : ℕ) (hn : n∈range (N+1)) : tri.filter (fun p => grade p=n) = antidiagonal n := by
    ext p
    change p ∈ (box.filter (fun p => grade p ≤ N)).filter (fun p => grade p=n) ↔ p∈antidiagonal n
    simp only [mem_filter,mem_antidiagonal,box,mem_product,mem_range,grade] at *
    omega
  have ei : (∑ n ∈ range (N+1),∑ j ∈ range (n+1),f (j,n-j))=∑ p∈tri,f p := by
    rw [←sum_fiberwise_of_maps_to inside f]
    apply sum_congr rfl
    intro n hn
    rw [fiber n hn,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [ei,←sum_product]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => hf p)

theorem family_triangle (θ r : ℝ) (hr : 0≤r) (N : ℕ) :
    (∑ n ∈ range (N+1),layer r θ n) ≤ finiteMajorant (withoutConstant (affineCoeff 1 2 (coeff θ))) r N := by
  have w (j k : ℕ) : withoutConstant (affineCoeff 1 2 (coeff θ)) j k=2*coeff θ j k := by
    by_cases h : j=0 ∧ k=0
    · rcases h with ⟨rfl,rfl⟩; simp [withoutConstant,coeff_zero]
    · simp [withoutConstant,affineCoeff,h]
  have ht := triangle_le_rectangle (fun p => 2*weight (coeff θ) r p)
    (fun p => mul_nonneg (by norm_num) (weight_nonneg _ hr p)) N
  simpa only [layer,finiteMajorant,w,norm_mul,Complex.norm_ofNat,weight,mul_assoc] using ht

theorem explicit_family_upper_rectangle :
    1+2/(10:ℝ)^62 < finiteMajorant (withoutConstant (affineCoeff 1 2 (coeff Center.angle))) hi 150 :=
  Center.explicit_upper_150.trans_le (family_triangle _ _ (endpoints_ordered.1.le.trans endpoints_ordered.2.1.le) 150)

#print axioms explicit_family_upper_rectangle
end
end BidiscBohr.Witness
