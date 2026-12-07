import PolarNumericalClosure
import SignedDifferenceGerm

open Matrix Finset Optim.BohrRadius Bidisc.Agler Bohr135.Polar
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace BidiscBohr.SupportLayers
noncomputable section

/-- The actual signed model uses the same accretive defect and state as the
difference germ feeding the support, so only the normalized scalar remains. -/
theorem signed_mass_of_numerics (num : TerminalNumerics)
    {H : ℂ × ℂ → ℂ} {coeff weight : ℕ → ℕ → ℂ} {θ t r : ℝ}
    (M : SignedModel H coeff weight θ t) (hθ : θ∈Original.angles) (ht : t≤1/20000)
    (hrng : 30282450/100000000 ≤ r ∧ r ≤ 30282530/100000000) :
    Summable (weightedMass (normalizedCoeff M) r) ∧
    (∑' d,weightedMass (normalizedCoeff M) r d)+t/1000≤Original.familyMaximum r/2 := by
  obtain ⟨hv,hY,hrot,hd⟩ := signed_matrix_bloch M
  obtain ⟨hc,htrace⟩ := signed_matrix_base M
  let u := leftU (Real.cos θ) (Real.sin θ) M.v
  let q := leftQ (Real.cos θ) (Real.sin θ) M.v
  have hb := true_transfer_of_numerics num θ hθ (planeState M.v) hv (signed_matrix_analytic M)
    (signed_matrix_accretive M) hc (signed_difference_germ M) hrng u q hd hY hrot (htrace.trans_le ht)
  change Summable (weightedMass (fun j k => signedPolar M j k-(signedPolar M j k-normalizedCoeff M j k)) r) ∧
    (∑' d, weightedMass (fun j k => signedPolar M j k-(signedPolar M j k-normalizedCoeff M j k)) r d)+
       (2*(matrixDefect M (0,0)).trace.re)/1000≤_ at hb
  simpa only [sub_sub_cancel,htrace] using hb

/-- Rectangular C59 majorants of any original coefficient array that agrees
in magnitude with the gauged model are bounded by the family's full maximum. -/
theorem signed_rectangle_of_numerics (num : TerminalNumerics)
    {H : ℂ × ℂ → ℂ} {coeff weight : ℕ → ℕ → ℂ} {θ t r : ℝ}
    (M : SignedModel H coeff weight θ t) (hθ : θ∈Original.angles) (ht : t≤1/20000)
    (hrng : 30282450/100000000 ≤ r ∧ r ≤ 30282530/100000000)
    (aH : ℕ → ℕ → ℂ) (hn : ∀ j k, ‖M.coeff j k‖=‖aH j k‖) (N : ℕ) :
    finiteMajorant (PositiveReal.withoutConstant aH) r N + t/500 ≤ Original.familyMaximum r := by
  have hu := signed_mass_of_numerics num M hθ ht hrng
  have h (j k : ℕ) (hjk : 0<j+k) : ‖aH j k‖≤2*‖normalizedCoeff M j k‖ := by
    have h0 : (j,k)≠(0,0) := by rintro ⟨⟩;omega
    rw [←hn,normalizedCoeff,Bidisc.CoeffGram.constCoeff,if_neg h0,sub_zero,norm_div]
    norm_num <;> linarith
  have hr : 0≤r := by linarith only [hrng.1]
  linarith only [normalized_rectangle_le aH _ hr hu.1 h N,hu.2]

#print axioms signed_mass_of_numerics
#print axioms signed_rectangle_of_numerics
end
end BidiscBohr.SupportLayers
