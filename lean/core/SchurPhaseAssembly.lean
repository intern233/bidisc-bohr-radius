import SchurInverseControl
open Matrix
open scoped Matrix.Norms.Operator
noncomputable section
namespace BidiscBohr.SchurCert

theorem mid_error (P Q U X Y M₀ : M)
    (hX : ∀ i j, ‖X i j‖≤(2:ℝ)^45) (hY : ∀ i j, ‖Y i j‖≤(2:ℝ)^45)
    (hP : ∀ i j, ‖(1-P*X) i j‖≤1/(2:ℝ)^176) (hQ : ∀ i j, ‖(1-Q*Y) i j‖≤1/(2:ℝ)^176)
    (hu : ∀ i j, ‖U i j‖≤4)
    (hm : ∀ i j, ‖(approxBase P Q U X Y-M₀) i j‖≤1/(2:ℝ)^77) (i j : Fin 66) :
    ‖(trueBase P Q U-M₀) i j‖≤1/(2:ℝ)^76 := by
  have h1 := schur_posterior P Q U X Y hX hY hP hQ hu i j
  have hs := (norm_add_le ((trueBase P Q U-approxBase P Q U X Y) i j)
      ((approxBase P Q U X Y-M₀) i j)).trans (add_le_add h1 (hm i j))
  simp only [Matrix.sub_apply,sub_add_sub_cancel] at hs
  exact hs.trans (by norm_num)

theorem phase_enclosures (A : M) (B BM : Fin 63 → M) (D₀ : M) (D₁ : Fin 7 → M)
    (hb : ∀ m i j, ‖(B m-BM m) i j‖≤1/(2:ℝ)^76)
    (hB : ∀ k : Fin 7, ∀ i j, ‖(BM ⟨k.val,by omega⟩-D₁ k) i j‖≤3/(4*(2:ℝ)^50))
    (hA : ∀ i j, ‖(A-(∑ m, BM m)-D₀) i j‖≤3/(4*(2:ℝ)^50)) :
    (∀ k : Fin 7, ∀ i j, ‖(B ⟨k.val,by omega⟩-D₁ k) i j‖<1/(2:ℝ)^50) ∧
      ∀ i j, ‖(A-(∑ m, B m)-D₀) i j‖<1/(2:ℝ)^50 := by
  constructor
  · intro k i j
    let a : Fin 63 := ⟨k.val,by omega⟩
    have ht := (norm_add_le ((B a-BM a) i j) ((BM a-D₁ k) i j)).trans
      (add_le_add (hb a i j) (hB k i j))
    simp only [Matrix.sub_apply,sub_add_sub_cancel] at ht
    exact ht.trans_lt (by norm_num)
  · intro i j
    have hs : ‖∑ m, (BM m-B m) i j‖ ≤ 63*(1/(2:ℝ)^76) := by
      calc
        _ ≤ ∑ m : Fin 63, ‖(BM m-B m) i j‖ := norm_sum_le _ _
        _ ≤ ∑ _m : Fin 63, 1/(2:ℝ)^76 := Finset.sum_le_sum (fun m _ => by
          simpa only [Matrix.sub_apply,norm_sub_rev] using hb m i j)
        _ = _ := by simp
    have h := (norm_add_le ((A-(∑ m, BM m)-D₀) i j) (∑ m, (BM m-B m) i j)).trans
      (add_le_add (hA i j) hs)
    simp only [Matrix.sub_apply,Matrix.sum_apply,Finset.sum_sub_distrib] at h ⊢
    have e : A i j - (∑ m, BM m i j) - D₀ i j + ((∑ m, BM m i j) - (∑ m, B m i j)) =
        A i j-(∑ m, B m i j) - D₀ i j := by abel
    rw [e] at h
    exact h.trans_lt (by norm_num)

#print axioms phase_enclosures
end BidiscBohr.SchurCert
