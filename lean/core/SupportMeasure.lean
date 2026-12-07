import HermitianCertificate
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Support inequalities for positive matrix densities. A zero-moment
correction can be added to the symbol without changing the functional.
The trace pairing uses the transpose convention from the manuscript. -/
open MeasureTheory Matrix
open scoped ComplexOrder
namespace BidiscBohr.Support
variable {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]

def pairing (A P : Matrix n n ℂ) : ℝ := (A.transpose * P).trace.re

theorem pairing_add (A B P : Matrix n n ℂ) : pairing (A+B) P = pairing A P + pairing B P := by
  simp [pairing, Matrix.add_mul]

theorem pairing_sub (A B P : Matrix n n ℂ) : pairing (A-B) P = pairing A P - pairing B P := by
  simp [pairing, Matrix.sub_mul]

theorem pairing_scalar (η : ℝ) (P : Matrix n n ℂ) :
    pairing (η • (1:Matrix n n ℂ)) P = η * P.trace.re := by
  simp [pairing,Matrix.smul_mul,Matrix.trace_smul,Complex.real_smul]

theorem pointwise_support {A C P : Matrix n n ℂ} {η : ℝ} (hP : P.PosSemidef)
    (hA : ((A+C)-η • (1:Matrix n n ℂ)).PosSemidef) :
    η * P.trace.re ≤ pairing A P + pairing C P := by
  have hn := (Complex.nonneg_iff.mp
    (BidiscBohr.Certificate.trace_pairing_nonneg hA.transpose hP)).1
  change 0 ≤ pairing _ P at hn
  rwa [pairing_sub,pairing_add,pairing_scalar,sub_nonneg] at hn

/-- Finite or continuous matrix densities under an arbitrary measure.
A zero tracial moment removes the mixed-frequency correction exactly. -/
theorem integrated_support (μ : Measure Ω) (A C P : Ω → Matrix n n ℂ) (η : ℝ)
    (hP : ∀ᵐ x ∂μ, (P x).PosSemidef)
    (hA : ∀ᵐ x ∂μ, ((A x+C x)-η • (1:Matrix n n ℂ)).PosSemidef)
    (ha : Integrable (fun x => pairing (A x) (P x)) μ)
    (hc : Integrable (fun x => pairing (C x) (P x)) μ)
    (ht : Integrable (fun x => (P x).trace.re) μ)
    (hzero : (∫ x, pairing (C x) (P x) ∂μ) = 0) :
    η * (∫ x, (P x).trace.re ∂μ) ≤ ∫ x, pairing (A x) (P x) ∂μ := by
  have he : ∀ᵐ x ∂μ, η * (P x).trace.re ≤ pairing (A x) (P x) + pairing (C x) (P x) := by
    filter_upwards [hP,hA] with x hp hx using pointwise_support hp hx
  have h := integral_mono_ae (ht.const_mul η) (ha.add hc) he
  change (∫ x, η*(P x).trace.re ∂μ) ≤ (∫ x, pairing (A x) (P x) + pairing (C x) (P x) ∂μ) at h
  rwa [integral_const_mul,integral_add ha hc,hzero,add_zero] at h

#print axioms integrated_support
end BidiscBohr.Support
