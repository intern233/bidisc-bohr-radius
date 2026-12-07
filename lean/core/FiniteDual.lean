import GramData
import HermitianCertificate
import Mathlib.LinearAlgebra.Matrix.Trace

open scoped BigOperators ComplexOrder ComplexConjugate
open Matrix Finset
namespace Bidisc.CoeffGram
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

def firstBoundary (o : ι) (h : ι → ℂ) : M := fun i j =>
  (if j=o then h i else 0) + (if i=o then conj (h j) else 0)

theorem boundary_reindex (e : ι → ℕ × ℕ) (o : ι) (he : ∀ i, e i=(0,0) ↔ i=o)
    (a : ℕ → ℕ → ℂ) :
    (fun i j => boundary a (e i) (e j)) = firstBoundary o (fun i => a (e i).1 (e i).2) := by
  funext i j
  simp only [firstBoundary,boundary,he,starRingEnd_apply]

theorem trace_boundary (o : ι) (h : ι → ℂ) (Z : M) :
    (Z * firstBoundary o h).trace = (∑ j, Z o j * h j) + ∑ i, Z i o * conj (h i) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,firstBoundary,mul_add,
    mul_ite,mul_zero,Finset.sum_add_distrib]
  simp [Finset.sum_ite_irrel]

theorem trace_shift (J Z G : M) :
    ((J.conjTranspose*Z*J-Z)*G).trace = -(Z*(G-J*G*J.conjTranspose)).trace := by
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_sub,neg_sub]
  congr 1
  simpa only [Matrix.mul_assoc] using
    (Matrix.trace_mul_comm J.conjTranspose (Z*J*G))

def shiftDual (J Z : M) := J.conjTranspose*Z*J-Z

theorem dual_trace_boundary (J₁ J₂ Z G₁ G₂ : M) (o : ι) (h : ι → ℂ)
    (hg : G₁+G₂-J₁*G₁*J₁.conjTranspose-J₂*G₂*J₂.conjTranspose = firstBoundary o h) :
    ((shiftDual J₁ Z)*G₁).trace + ((shiftDual J₂ Z)*G₂).trace =
      -((∑ j, Z o j*h j) + ∑ i, Z i o*conj (h i)) := by
  rw [shiftDual,shiftDual,trace_shift,trace_shift,← neg_add,← Matrix.trace_add,
    ← Matrix.mul_add,← trace_boundary]
  congr 3
  calc
    _ = G₁+G₂-J₁*G₁*J₁.conjTranspose-J₂*G₂*J₂.conjTranspose := by abel
    _ = firstBoundary o h := hg

/-- Certificate normalization in first-column coordinates. The row is the
conjugate column. This keeps the check independent of the other entries. -/
theorem dual_slack (J₁ J₂ Z G₁ G₂ : M) (o : ι) (h u : ι → ℂ) (rad : ι → ℝ) (B : ℝ)
    (hg : G₁+G₂-J₁*G₁*J₁.conjTranspose-J₂*G₂*J₂.conjTranspose = firstBoundary o h)
    (h0 : h o = 1) (hrow : ∀ i, Z o i = conj (Z i o))
    (hcol : ∀ i, Z i o = if i=o then -(B:ℂ)/2 else (rad i:ℂ)*u i/2)
    (hu : ∀ i, i≠o → u i * conj (h i) = (‖h i‖:ℂ)) :
    (((shiftDual J₁ Z)*G₁).trace + ((shiftDual J₂ Z)*G₂).trace).re =
      B - ∑ i, if i=o then 0 else rad i*‖h i‖ := by
  have ea (i : ι) : Z i o * conj (h i) =
      (if i=o then -(B:ℂ)/2 else (rad i:ℂ)*(‖h i‖:ℂ)/2) := by
    rw [hcol]
    split_ifs with e
    · simp [e,h0]
    · rw [div_mul_eq_mul_div,mul_assoc,hu i e]
  have eb (i : ι) : Z o i * h i = Z i o * conj (h i) := by
    have hh := congrArg (fun z : ℂ => conj z) (ea i)
    rw [map_mul,Complex.conj_conj,← hrow] at hh
    rw [hh,ea]
    by_cases e : i=o <;>
      simp only [e,if_true,if_false,map_div₀,map_neg,map_mul,Complex.conj_ofReal,map_ofNat]
  rw [dual_trace_boundary _ _ _ _ _ _ _ hg]
  simp_rw [eb,ea]
  have e (i : ι) : (if i=o then -(B:ℂ)/2 else (rad i:ℂ)*(‖h i‖:ℂ)/2) =
      ((if i=o then -(B:ℂ) else 0) + (if i=o then 0 else (rad i:ℂ)*(‖h i‖:ℂ)))/2 := by
    split_ifs <;> ring
  simp_rw [e,div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have ee : (∑ i, if i=o then 0 else (rad i:ℂ)*(‖h i‖:ℂ)) =
      (↑(∑ i, if i=o then 0 else rad i*‖h i‖ : ℝ):ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : i=o <;> simp [he]
  rw [ee]
  simp only [← Complex.ofReal_neg,← Complex.ofReal_add,← Complex.ofReal_ofNat,
    ← Complex.ofReal_inv,← Complex.ofReal_mul,Complex.ofReal_re]
  ring

theorem majorant_le_of_positive_dual (J₁ J₂ Z G₁ G₂ : M) (o : ι) (h u : ι → ℂ) (rad : ι → ℝ) (B : ℝ)
    (hg : G₁+G₂-J₁*G₁*J₁.conjTranspose-J₂*G₂*J₂.conjTranspose = firstBoundary o h)
    (h1 : G₁.PosSemidef) (h2 : G₂.PosSemidef) (d1 : (shiftDual J₁ Z).PosSemidef)
    (d2 : (shiftDual J₂ Z).PosSemidef) (h0 : h o = 1) (hrow : ∀ i, Z o i = conj (Z i o))
    (hcol : ∀ i, Z i o = if i=o then -(B:ℂ)/2 else (rad i:ℂ)*u i/2)
    (hu : ∀ i, i≠o → u i * conj (h i) = (‖h i‖:ℂ)) :
    (∑ i, if i=o then 0 else rad i * ‖h i‖) ≤ B := by
  have hn := add_nonneg (BidiscBohr.Certificate.trace_pairing_nonneg d1 h1)
    (BidiscBohr.Certificate.trace_pairing_nonneg d2 h2)
  have hr := (Complex.nonneg_iff.mp hn).1
  rw [dual_slack _ _ _ _ _ _ _ _ _ _ hg h0 hrow hcol hu] at hr
  linarith
#print axioms majorant_le_of_positive_dual
end
end Bidisc.CoeffGram
