import TransferFourier
import GermUnique
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Ring.Units

/-! Coefficients of the actual resolvent product on radial slices. -/
open Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder
namespace BidiscBohr.SupportLayers
noncomputable section

def convolution (f g : ℕ → Mat) (n : ℕ) : Mat :=
  ∑ k ∈ range (n+1), f k * g (n-k)

theorem product_hasSum {f g : ℕ → Mat} {F G : Mat} {z : ℂ}
    (hf : HasSum (fun n => z^n • f n) F) (hg : HasSum (fun n => z^n • g n) G) :
    HasSum (fun n => z^n • convolution f g n) (F*G) := by
  have h := hasSum_sum_range_mul_of_summable_norm hf.summable.norm hg.summable.norm
  rw [hf.tsum_eq,hg.tsum_eq] at h
  apply h.congr_fun
  intro n
  rw [convolution, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by simpa only [mem_range, Nat.lt_succ_iff] using hk
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, Nat.add_sub_of_le hkn]

private theorem conv_right_bound (f B : ℕ → Mat) (t : ℝ) (h₀ : ‖f 0‖ ≤ t/2)
    (h : ∀ k : ℕ, 0 < k → ‖f k‖ ≤ t) (hB : ∀ k, ‖B k‖ ≤ 1) (n : ℕ) :
    ‖convolution f B n‖ ≤ t/2 + n*t := by
  calc
    _ ≤ ∑ k ∈ range (n+1), ‖f k * B (n-k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ range (n+1), if k=0 then t/2 else t := by
      apply sum_le_sum
      intro k _
      have hmul := (norm_mul_le (f k) (B (n-k))).trans
        (mul_le_of_le_one_right (norm_nonneg _) (hB _))
      split_ifs with he
      · simpa [he] using hmul.trans (he ▸ h₀)
      · exact hmul.trans (h k (Nat.pos_of_ne_zero he))
    _ = _ := by rw [sum_range_succ']; simp [add_comm]

private theorem half_count (t : ℝ) (n : ℕ) :
    2*(∑ k ∈ range (n+1), (t/2 + (k:ℝ)*t)) = t*((n:ℝ)+1)^2 := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast; ring

/-- Both Neumann series have contractive homogeneous terms, and the
zero-frequency term of F has half the mass of the positive frequencies. -/
theorem product_norm (A f B : ℕ → Mat) (t : ℝ) (hA : ∀ k, ‖A k‖ ≤ 1)
    (hB : ∀ k, ‖B k‖ ≤ 1) (h₀ : ‖f 0‖ ≤ t/2) (h : ∀ k : ℕ, 0 < k → ‖f k‖ ≤ t)
    (n : ℕ) : 2 * ‖convolution A (convolution f B) n‖ ≤ t*((n:ℝ)+1)^2 := by
  have hs : ‖convolution A (convolution f B) n‖ ≤ ∑ k ∈ range (n+1), (t/2 + (k:ℝ)*t) := by
    calc
      _ ≤ ∑ k ∈ range (n+1), ‖A k * convolution f B (n-k)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ range (n+1), (t/2 + ((n-k:ℕ):ℝ)*t) := by
        apply sum_le_sum
        intro k _
        exact ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hA k))).trans
          (conv_right_bound f B t h₀ h hB (n-k))
      _ = _ := by simpa only [Nat.add_sub_cancel] using
          (sum_range_reflect (fun k : ℕ => t/2+(k:ℝ)*t) (n+1))
  rw [← half_count]
  linarith

abbrev State := EuclideanSpace ℂ (Fin 2)

def expectation (v : State) : Mat →L[ℂ] ℂ :=
  (innerSL ℂ v).comp ((ContinuousLinearMap.apply ℂ State v).comp
    (Matrix.toEuclideanCLM (n:=Fin 2) (𝕜:=ℂ)).toAlgEquiv.toLinearMap.toContinuousLinearMap)

theorem expectation_bound (v : State) (hv : ‖v‖ ≤ 1) (X : Mat) :
    ‖expectation v X‖ ≤ ‖X‖ := by
  change ‖inner ℂ v (Matrix.toEuclideanCLM (n:=Fin 2) (𝕜:=ℂ) X v)‖ ≤ ‖X‖
  refine (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hv).trans ?_)
  exact ((Matrix.toEuclideanCLM (n:=Fin 2) (𝕜:=ℂ) X).le_opNorm v).trans
    (mul_le_of_le_one_right (norm_nonneg _) hv)

def leftTerms (Z U : Mat) (k : ℕ) := (Z*U)^k * Z
def rightTerms (Z U : Mat) (k : ℕ) := U * (Z*U)^k

theorem blocks_contract (Z U : Mat) (hZ : ‖Z‖ ≤ 1) (hU : ‖U‖ ≤ 1) (k : ℕ) :
    ‖leftTerms Z U k‖ ≤ 1 ∧ ‖rightTerms Z U k‖ ≤ 1 := by
  have h := (norm_mul_le Z U).trans ((mul_le_of_le_one_right (norm_nonneg _) hU).trans hZ)
  have hk := (norm_pow_le (Z*U) k).trans (pow_le_one₀ (norm_nonneg _) h)
  exact ⟨(norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hZ).trans hk),
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hk).trans hU)⟩

/-- The shifted coefficients of twice the product. The initial zero is the
explicit Z on the left of the transfer function. -/
def productCoeffs (Z U : Mat) (v : State) (f : ℕ → Mat) : ℕ → ℂ
  | 0 => 0
  | n+1 => 2 * expectation v (convolution (leftTerms Z U) (convolution f (rightTerms Z U)) n)

/-- Direct coefficient estimate with the Herglotz and count steps combined. -/
theorem actual_product_norm (Z U : Mat) (hZ : ‖Z‖ ≤ 1) (hU : ‖U‖ ≤ 1)
    (v : State) (hv : ‖v‖ ≤ 1) (F : ℂ → Mat) (f : ℕ → Mat)
    (hF : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun k => z^k • f k) (F z))
    (hp : ∀ z : ℂ, ‖z‖ < 1 → (F z + star (F z)).PosSemidef)
    (hc : (f 0).PosSemidef) (d : ℕ) :
    ‖productCoeffs Z U v f d‖ ≤ 2*(f 0).trace.re*(d:ℝ)^2 := by
  cases d with
  | zero => simp [productCoeffs]
  | succ n =>
    obtain ⟨hz,hp'⟩ := matrix_carath _ _ hF hp hc
    have p := product_norm (leftTerms Z U) f (rightTerms Z U) (2*(f 0).trace.re)
      (fun k => (blocks_contract Z U hZ hU k).1) (fun k => (blocks_contract Z U hZ hU k).2)
      (by linarith) hp' n
    rw [productCoeffs, norm_mul, Complex.norm_ofNat, Nat.cast_succ]
    exact (mul_le_mul_of_nonneg_left (expectation_bound v hv _) (by positivity)).trans p

/-- The pointwise function whose Taylor coefficients are estimated above. -/
def sliceProduct (Z U : Mat) (v : State) (F : ℂ → Mat) (z : ℂ) : ℂ :=
  let R := Ring.inverse (1-z • (Z*U))
  2*z * expectation v ((R*Z)*(F z*(U*R)))

theorem product_series (Z U : Mat) (hZ : ‖Z‖ ≤ 1) (hU : ‖U‖ ≤ 1)
    (v : State) (F : ℂ → Mat) (f : ℕ → Mat) {z : ℂ} (hz : ‖z‖ < 1)
    (hF : HasSum (fun k => z^k • f k) (F z)) :
    HasSum (fun k => productCoeffs Z U v f k * z^k) (sliceProduct Z U v F z) := by
  have hzu : ‖Z*U‖ ≤ 1 :=
    (norm_mul_le Z U).trans ((mul_le_of_le_one_right (norm_nonneg _) hU).trans hZ)
  have hnorm : ‖z • (Z*U)‖ < 1 := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hzu).trans_lt hz
  let R := Ring.inverse (1-z • (Z*U))
  have hR : HasSum (fun n : ℕ => z^n • (Z*U)^n) R := by
    simpa only [smul_pow] using hasSum_geom_series_inverse (z • (Z*U)) hnorm
  have hA : HasSum (fun n => z^n • leftTerms Z U n) (R*Z) := by
    simpa only [leftTerms,smul_mul_assoc] using hR.mul_right Z
  have hB : HasSum (fun n => z^n • rightTerms Z U n) (U*R) := by
    simpa only [rightTerms,mul_smul_comm] using hR.mul_left U
  have hX := (expectation v).hasSum (product_hasSum hA (product_hasSum hF hB))
  have htail := hX.mul_left (2*z)
  apply (hasSum_nat_add_iff' 1).mp
  simp only [sum_range_one, productCoeffs,zero_mul,sub_zero]
  apply htail.congr_fun
  intro n
  rw [map_smul, smul_eq_mul, pow_succ]
  ring

#print axioms actual_product_norm
#print axioms product_series
end
end BidiscBohr.SupportLayers
