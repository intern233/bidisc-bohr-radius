import FamilyPositive
import CircularLower

/-! Uniform absolute summability of the model's exact Taylor coefficients on
every strictly smaller closed bidisc. All angles share the same geometric
majorant, by the slice Carathéodory estimate for the positive-real family. -/

namespace BidiscBohr.Original
open Optim.BohrRadius PositiveReal
open BidiscBohr.CircularLower

theorem family_coeff_le_one (θ : ℝ) (j k : ℕ) : ‖coeff θ j k‖ ≤ 1 := by
  by_cases e : j=0 ∧ k=0
  · rcases e with ⟨rfl,rfl⟩
    simp
  · have hc := circular_of_normalized (family_normalized θ) (family_positive_germ θ)
    have h := individual_coeff _ hc (j := j) (k := k) (by omega)
    simp [affineCoeff,e] at h
    linarith

theorem family_uniform_envelope : UniformEnvelope := by
  intro R hR
  let M (i : ℕ × ℕ) := R^i.1 * R^i.2
  have hs := summable_geometric_of_lt_one hR.1.le hR.2
  refine ⟨M, hs.mul_of_nonneg hs (pow_nonneg hR.1.le) (pow_nonneg hR.1.le), ?_⟩
  intro θ _ i
  simp only [weight,M,← pow_add]
  exact mul_le_of_le_one_left (pow_nonneg hR.1.le _) (family_coeff_le_one θ _ _)

theorem family_strictly_increasing :
    StrictMonoOn familyMaximum (Set.Ioo (0 : ℝ) 1) := family_strictMono family_uniform_envelope

theorem family_maximum_continuous {R : ℝ} (hR : R ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousOn familyMaximum (Set.Icc 0 R) := family_continuous family_uniform_envelope hR


theorem phi_zero (θ : ℝ) : phi 0 θ = 0 := by
  have hz (i : ℕ × ℕ) : weight (coeff θ) 0 i = 0 := by
    obtain ⟨j,k⟩ := i
    cases j <;> cases k <;> simp [weight]
  simp [phi,hz]

theorem family_zero : familyMaximum 0 = 0 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨0,⟨le_rfl, by positivity⟩,phi_zero _⟩,?_⟩
  rintro _ ⟨θ,_,rfl⟩
  exact (phi_zero θ).le

theorem first_order_bound {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) {θ : ℝ} (hθ : θ ∈ angles) :
    2*r ≤ phi r θ := by
  let s : Finset (ℕ × ℕ) := {(1,0),(0,1)}
  have hs := phi_summable family_uniform_envelope hr hθ
  have hle := hs.sum_le_tsum s (fun i _ => weight_nonneg _ hr.1.le i)
  have hsum : ∑ i ∈ s, weight (coeff θ) r i = r := by
    simp [s,weight,(coeff_first θ).1,(coeff_first θ).2,norm_phase]
    ring
  rw [hsum] at hle
  exact mul_le_mul_of_nonneg_left hle (by norm_num)

theorem unique_family_root :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ familyMaximum r = 1 := by
  let R : ℝ := 3/4
  have hR : R ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num [R]
  obtain ⟨θ,hθ,heq,_⟩ := family_attains family_uniform_envelope hR
  have hone : (1 : ℝ) < familyMaximum R := by
    rw [← heq]
    exact lt_of_lt_of_le (by norm_num [R]) (first_order_bound hR hθ)
  have inrange : (1 : ℝ) ∈ Set.Ioo (familyMaximum 0) (familyMaximum R) := by
    rw [family_zero]
    exact ⟨zero_lt_one,hone⟩
  obtain ⟨ρ,hρ,heqρ⟩ := intermediate_value_Ioo hR.1.le
    (family_maximum_continuous hR) inrange
  have hu : ρ ∈ Set.Ioo (0:ℝ) 1 := ⟨hρ.1,hρ.2.trans hR.2⟩
  exact ⟨ρ,⟨hu,heqρ⟩,fun _ h => family_strictly_increasing.injOn h.1 hu (h.2.trans heqρ.symm)⟩

/-- The root is defined by the model family alone. -/
noncomputable def modelRadius : ℝ := unique_family_root.exists.choose

theorem modelRadius_spec : modelRadius ∈ Set.Ioo (0 : ℝ) 1 ∧ familyMaximum modelRadius = 1 :=
  unique_family_root.exists.choose_spec

theorem bohrRadius_le_modelRadius : bohrRadius ≤ modelRadius := by
  by_contra! h
  obtain ⟨s,hs,hsm⟩ := exists_between (lt_min h modelRadius_spec.1.2)
  have hs' : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨modelRadius_spec.1.1.trans hs,(lt_min_iff.mp hsm).2⟩
  have hadd : IsBohrAdmissible s :=
    (admissible_iff_le_radius hs'.1.le).2 (lt_min_iff.mp hsm).1.le
  have hval : 1 < familyMaximum s := modelRadius_spec.2 ▸
    (family_strictly_increasing modelRadius_spec.1 hs' hs)
  exact (violated_iff s).mp (cayley_violation s hs' hval) hadd

theorem bohrRadius_eq_modelRadius_iff :
    bohrRadius = modelRadius ↔ HasPositiveRealBound modelRadius := by
  rw [← admissible_iff_positiveReal,admissible_iff_le_radius modelRadius_spec.1.1.le]
  exact ⟨fun h => h.ge,fun h => le_antisymm bohrRadius_le_modelRadius h⟩

theorem main_of_comparison_and_numerics (tests : EndpointTests) (angle : AngleTests)
    (schur : SchurComparison) : MainStatement :=
  main_of_inputs family_uniform_envelope tests angle schur cayley_violation

#print axioms bohrRadius_le_modelRadius
#print axioms bohrRadius_eq_modelRadius_iff
#print axioms unique_family_root
#print axioms family_uniform_envelope
end BidiscBohr.Original
