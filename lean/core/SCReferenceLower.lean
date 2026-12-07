import SCTruncated
import SCReferenceProduct
open scoped ComplexOrder
namespace BidiscBohr.SC
open TorusCertificate
noncomputable section

theorem natural_entries (r : ℝ) (j k p q : ℕ) :
    symbolEntry rawProduct r j k p q = symbolEntry referenceProduct r j k p q := by
  unfold symbolEntry
  congr 1
  apply List.map_congr_left
  intro t ht
  have h := mem_simplex ht
  simp only [rawProduct,calcProduct_reference _ _ _ _ (by omega : t.1+t.2 ≤ 12)]

theorem natural_truncated (r : ℝ) (z w : ℂ) :
    truncatedSymbol rawProduct r z w = truncatedSymbol referenceProduct r z w := by
  unfold truncatedSymbol trueChannel trueWeights
  simp_rw [show symbolEntry rawProduct r = symbolEntry referenceProduct r by
    funext j k p q; exact natural_entries r j k p q]

/-- Page 9's true degree-twelve symbol uses the Taylor coefficients of the
two sparse numerators over the analytic denominator squared, and the phase
of each actual reference Taylor coefficient. -/
theorem reference_truncated_lift_psd (r : ℝ) (z w : ℂ)
    (hr : (30282450:ℝ)/100000000≤r ∧ r≤(30282530:ℝ)/100000000) (hz : ‖z‖=1) (hw : ‖w‖=1) :
    ((truncatedSymbol referenceProduct r z w + mixedSymbol z w) -
      (53919/1000000:ℝ) • (1:M)).PosSemidef := by
  rw [← natural_truncated]
  exact truncated_lift_psd r z w hr hz hw

#print axioms reference_truncated_lift_psd
end
end BidiscBohr.SC
