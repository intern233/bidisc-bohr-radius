import PolarMajorant
import AxisEnergy
import FamilyEnvelope

open Finset Optim.BohrRadius
namespace BidiscBohr.SupportLayers
noncomputable section

theorem central_mass_energy (θ r : ℝ) (d : ℕ) :
    weightedMass (polarModelCoeff (Real.cos θ) (Real.sin θ) 0 0) r d = Bohr135.Axis.energyTerm r θ d := by
  simp only [weightedMass,Bohr135.Axis.energyTerm,Bohr135.Axis.coeffLayer,polarModelCoeff_eq_original,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_comm]

theorem central_mass_hasSum {r θ : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) (hθ : θ ∈ Original.angles) :
    HasSum (weightedMass (polarModelCoeff (Real.cos θ) (Real.sin θ) 0 0) r) (Original.phi r θ/2) := by
  let f := Original.weight (Original.coeff θ) r
  have hs := (Original.phi_summable Original.family_uniform_envelope hr hθ).hasSum
  have h' := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A:=ℕ)).hasSum_iff.2 hs
  have hg : HasSum (fun d => ∑ p ∈ antidiagonal d,f p) (∑' p,f p) := by
    refine h'.sigma (fun d => ?_)
    simpa [Finset.sum_coe_sort, Finset.sum_attach] using hasSum_fintype (fun p : antidiagonal d => f p)
  rw [Original.phi,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)]
  apply hg.congr_fun
  intro d
  rw [weightedMass,sum_mul]
  apply sum_congr rfl
  intro p hp
  simp only [f,Original.weight,mem_antidiagonal.mp hp,polarModelCoeff_eq_original]

private theorem mixed_square (c s u q : ℝ) (hcs : c^2+s^2=1) (hd : u^2+q^2≤1) :
    ‖polarModelCoeff c s u q 1 1‖^2 = s^2*(1-c^2*(u^2+q^2)) := by
  calc
    _ = (c^2-1)^2 + (Real.sqrt (1-u^2-q^2)*s*c)^2 := by
      rw [polarModelCoeff_explicit,Complex.sq_norm]
      simp [Complex.normSq_apply,firstShift,doubleShift,reciprocalCoeff]
      ring
    _ = _ := by
      rw [show c^2-1= -s^2 by linarith,mul_pow,mul_pow,Real.sq_sqrt (by linarith)]
      linear_combination s^2*hcs

theorem mixed_modulus_loss (c s u q : ℝ) (hcs : c^2+s^2=1) (hs : 0≤s) (hd : u^2+q^2≤1) :
    ‖polarModelCoeff c s u q 1 1‖ + s*c^2*(u^2+q^2)/2 ≤ ‖polarModelCoeff c s 0 0 1 1‖ := by
  let z := c^2*(u^2+q^2)
  have hz : z≤1 := (mul_le_mul (show c^2≤1 by nlinarith only [hcs,sq_nonneg s]) hd
    (add_nonneg (sq_nonneg u) (sq_nonneg q)) zero_le_one).trans_eq (one_mul _)
  have hc := mixed_square c s 0 0 hcs (by norm_num)
  have hc' : ‖polarModelCoeff c s 0 0 1 1‖=s := (sq_eq_sq₀ (norm_nonneg _) hs).mp (by simpa using hc)
  have h := mixed_square c s u q hcs hd
  change _ = s^2*(1-z) at h
  have hm : ‖polarModelCoeff c s u q 1 1‖ ≤ s*(1-z/2) := by
    apply le_of_sq_le_sq _ (mul_nonneg hs (by linarith))
    rw [h]
    nlinarith only [sq_nonneg (s*z)]
  rw [hc']
  dsimp only [z] at hm
  linarith only [hm]

private theorem second_mass_loss (c s u q r : ℝ) (hcs : c^2+s^2=1) (hs : 0≤s) (hd : u^2+q^2≤1) :
    weightedMass (polarModelCoeff c s u q) r 2 + (r^2*s*c^2/2)*(u^2+q^2) ≤
      weightedMass (polarModelCoeff c s 0 0) r 2 := by
  have h := mixed_modulus_loss c s u q hcs hs hd
  have h₁ := polarModel_pair_domination c s u q hcs hd 0 2
  have h₂ := polarModel_pair_domination c s u q hcs hd 2 0
  have hall : ‖polarModelCoeff c s u q 0 2‖+‖polarModelCoeff c s u q 1 1‖+
      ‖polarModelCoeff c s u q 2 0‖+s*c^2*(u^2+q^2)/2 ≤
      ‖polarModelCoeff c s 0 0 0 2‖+‖polarModelCoeff c s 0 0 1 1‖+‖polarModelCoeff c s 0 0 2 0‖ := by
    linarith only [h,h₁,h₂]
  unfold weightedMass
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceSub,Nat.reduceAdd]
  linarith only [mul_le_mul_of_nonneg_right hall (sq_nonneg r)]

/-- Every true polar model is summable on the reported radius interval.
The exact diagonal coefficient of degree two gives the quadratic gap from its center. -/
theorem polar_mass_gap (θ u q r : ℝ) (hr : 0≤r) (hR : r ≤ (Support.R:ℝ)) (hs : 0 ≤ Real.sin θ)
    (hd : u^2+q^2≤1) :
    let c := Real.cos θ
    let s := Real.sin θ
    let model := polarModelCoeff c s u q
    let center := polarModelCoeff c s 0 0
    Summable (weightedMass model r) ∧
    (∑' d,weightedMass model r d) + (r^2*s*c^2/2)*(u^2+q^2) ≤ ∑' d, weightedMass center r d := by
  let c := Real.cos θ
  let s := Real.sin θ
  have hcs : c^2+s^2=1 := Real.cos_sq_add_sin_sq _
  let M := weightedMass (polarModelCoeff c s u q) r
  let C := weightedMass (polarModelCoeff c s 0 0) r
  have hc : Summable C := (Bohr135.Axis.true_energy_tail θ r hr hR).1.congr
    (fun d => (central_mass_energy θ r d).symm)
  have hl (d : ℕ) : M d ≤ C d := mul_le_mul_of_nonneg_right (polarModel_layer_domination c s u q hcs hd d) (pow_nonneg hr _)
  have hm : Summable M := hc.of_nonneg_of_le (fun d => mul_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (pow_nonneg hr _)) hl
  have hdiff := hc.sub hm
  have h := hdiff.sum_le_tsum ({2} : Finset ℕ) (fun d _ => sub_nonneg.mpr (hl d))
  simp only [sum_singleton] at h
  rw [hc.tsum_sub hm] at h
  change C 2-M 2 ≤ (∑' d,C d)-(∑' d,M d) at h
  have h2 := second_mass_loss c s u q r hcs hs hd
  change M 2+(r^2*s*c^2/2)*(u^2+q^2) ≤ C 2 at h2
  exact ⟨hm,by linarith only [h,h2]⟩

#print axioms central_mass_hasSum
#print axioms mixed_modulus_loss
#print axioms polar_mass_gap
end
end BidiscBohr.SupportLayers
