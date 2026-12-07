import TransferTailConsequences
import GermCalc
import Mathlib.Analysis.Matrix.Normed

/-! The row-column products in the symbol, with their actual bidisc Taylor germs. -/
open Matrix Finset Optim.BohrRadius Optim.BohrRadius.PositiveReal WithLp
open scoped Matrix.Norms.L2Operator InnerProductSpace
namespace BidiscBohr.SupportLayers
noncomputable section

open scoped Matrix.Norms.Frobenius in
def frob (A : Mat) : ℝ := ‖A‖

open scoped Matrix.Norms.Frobenius in
theorem frob_sq (A : Mat) : frob A ^ 2 = ∑ i, ∑ j, ‖A i j‖^2 := by
  rw [frob, Matrix.frobenius_norm_def]
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity : 0 ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2)]

open scoped Matrix.Norms.Frobenius in
theorem frob_sum_le {ι : Type*} (s : Finset ι) (f : ι → Mat) :
    frob (∑ i ∈ s, f i) ≤ ∑ i ∈ s, frob (f i) := norm_sum_le _ _

open scoped Matrix.Norms.Frobenius in
theorem frob_smul (z : ℂ) (A : Mat) : frob (z • A) = ‖z‖*frob A := norm_smul _ _

open scoped Matrix.Norms.Frobenius in
theorem frob_nonneg (A : Mat) : 0 ≤ frob A := norm_nonneg _

/-- Matrix of entrywise row-column products, in the manuscript's ab order. -/
def rowColumn (v : State) (A B : Mat) : Mat :=
  vecMulVec (star (ofLp v) ᵥ* A) (B *ᵥ ofLp v)

theorem expectation_single (v : State) (A B : Mat) (i j : Fin 2) :
    expectation v (A*(Matrix.single i j 1 * B)) = rowColumn v A B i j := by
  change inner ℂ v (Matrix.toEuclideanCLM (n:=Fin 2) (𝕜:=ℂ) _ v) = _
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, dotProduct_comm,
    ← mulVec_mulVec, ← mulVec_mulVec,dotProduct_mulVec, single_mulVec_eq,
    dotProduct_smul,dotProduct_single_one,one_mul]
  exact mul_comm _ _

private theorem vec_bound (B : Mat) (v : State) (hB : ‖B‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    (∑ i, ‖(B *ᵥ ofLp v) i‖ ^ 2) ≤ 1 := by
  let b := Matrix.toEuclideanCLM (n:=Fin 2) (𝕜:=ℂ) B v
  have h : ‖b‖ ≤ 1 := ((Matrix.toEuclideanCLM (n:=Fin 2) (𝕜:=ℂ) B).le_opNorm v).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hv).trans hB)
  have he : ‖b‖^2 = ∑ i, ‖(B *ᵥ ofLp v) i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _
  rw [← he]
  exact pow_le_one₀ (norm_nonneg _) h

theorem frob_rowColumn (v : State) (hv : ‖v‖ ≤ 1) (A B : Mat)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) : frob (rowColumn v A B) ≤ 1 := by
  have ha : (∑ i, ‖(star (ofLp v) ᵥ* A) i‖^2) ≤ 1 := by
    have hs := vec_bound Aᴴ v (by rwa [Matrix.l2_opNorm_conjTranspose]) hv
    simpa only [mulVec_conjTranspose,Pi.star_apply,norm_star] using hs
  have hb := vec_bound B v hB hv
  have eq : frob (rowColumn v A B)^2 =
      (∑ i, ‖(star (ofLp v) ᵥ* A) i‖^2) * (∑ j, ‖(B *ᵥ ofLp v) j‖^2) := by
    rw [frob_sq]
    simp only [rowColumn,vecMulVec_apply,norm_mul,mul_pow,← Finset.mul_sum,← Finset.sum_mul]
  exact le_of_sq_le_sq (by rw [eq,one_pow]; exact (mul_le_of_le_one_right (by positivity) hb).trans ha)
    zero_le_one

/-- The full analytic matrix of products A_a B_b. -/
def outerProduct (U : Mat) (v : State) (p : ℂ × ℂ) : Mat :=
  let Z := coordinates p
  let R := Ring.inverse (1-Z*U)
  rowColumn v (R*Z) (U*R)

theorem outer_as_transfer (U : Mat) (v : State) (i j : Fin 2) (p : ℂ × ℂ) :
    outerProduct U v p i j = (1/2:ℂ) * bidiscProduct U v (fun _ => Matrix.single i j 1) p := by
  rw [bidiscProduct, expectation_single]
  unfold outerProduct
  ring

def HasOuterCoefficients (U : Mat) (v : State) (a : ℕ → ℕ → Mat) : Prop :=
  ∀ i j, HasBidiscCoefficients (fun p => outerProduct U v p i j) (fun x y => a x y i j)

theorem exists_outer_coefficients (U : Mat) (hU : ‖U‖ ≤ 1) (v : State) :
    ∃ a : ℕ → ℕ → Mat, HasOuterCoefficients U v a := by
  have h (i j : Fin 2) := bidiscProduct_hasCoefficients U hU v
    (F:=fun _ => Matrix.single i j 1) analyticOn_const
  choose c hc using h
  refine ⟨fun x y i j => (1/2:ℂ) * c i j x y, fun i j => ?_⟩
  simpa only [outer_as_transfer] using Bidisc.CoeffGram.germ_scale (hc i j) (1/2:ℂ)

def outerLayer (Z U : Mat) (v : State) : ℕ → Mat
  | 0 => 0
  | n+1 => ∑ l ∈ range (n+1), rowColumn v (leftTerms Z U l) (rightTerms Z U (n-l))

def matrixLayer (a : ℕ → ℕ → Mat) (ζ : ℂ) (d : ℕ) : Mat :=
  fun i j => sliceCoeff (fun x y => a x y i j) ζ d

/-- Identification of the Fourier-polynomial layer with the outer products
of the genuine left and right Neumann terms. -/
theorem matrixLayer_eq_outerLayer {U : Mat} (hU : ‖U‖ ≤ 1) {v : State}
    {a : ℕ → ℕ → Mat} (ha : HasOuterCoefficients U v a) (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) (d : ℕ) :
    matrixLayer a ζ d = outerLayer (coordinates (ζ,1)) U v d := by
  let Z := coordinates (ζ,1)
  have hZ : ‖Z‖ ≤ 1 := (coordinates_norm _).trans (max_le hζ (by simp))
  ext i j
  let J := (Matrix.single i j 1 : Mat)
  let f := fun k : ℕ => if k=0 then J else 0
  have hJ (z : ℂ) : HasSum (fun k => z^k • f k) J := by
    convert! (hasSum_ite_eq (0:ℕ) J) using 1
    funext k; by_cases hk : k=0 <;> simp [f,hk]
  have hconv (B : ℕ → Mat) (n : ℕ) : convolution f B n = J*B n := by
    simp [convolution,f,ite_mul]
  have hentry (n : ℕ) : (1/2:ℂ)*productCoeffs Z U v f n = outerLayer Z U v n i j := by
    cases n with
    | zero => simp [productCoeffs,outerLayer]
    | succ n =>
      simp only [productCoeffs,outerLayer,convolution, map_sum, Matrix.sum_apply]
      change (1/2:ℂ)*(2*∑ l ∈ range (n+1), expectation v (leftTerms Z U l *
        convolution f (rightTerms Z U) (n-l))) = _
      simp only [hconv,J,expectation_single]
      ring
  have hprod (z : ℂ) (hz : ‖z‖ < 1) : HasSum (fun n => outerLayer Z U v n i j*z^n)
      (outerProduct U v (z*ζ,z) i j) := by
    rw [outer_as_transfer,bidiscProduct_slice]
    apply ((product_series Z U hZ hU v (fun _ => J) f hz (hJ z)).mul_left (1/2:ℂ)).congr_fun
    intro n
    rw [← hentry]; ring
  have han : AnalyticOn ℂ (fun p => outerProduct U v p i j) unitBidisc := by
    simp_rw [outer_as_transfer]
    exact analyticOn_const.mul (bidiscProduct_analytic U hU v analyticOn_const)
  have hseries := FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    ((Bidisc.CoeffGram.scalar_series (q:=1) zero_lt_one (fun z hz =>
      slice_hasSum han (ha i j) hζ hz)).eq_formalMultilinearSeries
      (Bidisc.CoeffGram.scalar_series zero_lt_one hprod))
  exact congrFun hseries d

theorem frob_matrixLayer {U : Mat} (hU : ‖U‖ ≤ 1) {v : State} (hv : ‖v‖ ≤ 1)
    {a : ℕ → ℕ → Mat} (ha : HasOuterCoefficients U v a) (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) (d : ℕ) :
    frob (matrixLayer a ζ d) ≤ (d:ℝ) := by
  rw [matrixLayer_eq_outerLayer hU ha ζ hζ d]
  let Z := coordinates (ζ,1)
  have hZ : ‖Z‖ ≤ 1 := (coordinates_norm _).trans (max_le hζ (by simp))
  cases d with
  | zero =>
    have h : frob (0:Mat) = 0 := by
      have he := frob_sq (0:Mat)
      simp only [Matrix.zero_apply,norm_zero,zero_pow (by decide : (2:ℕ)≠0),sum_const_zero] at he
      exact sq_eq_zero_iff.mp he
    simp [outerLayer,h]
  | succ n =>
    apply (frob_sum_le _ _).trans
    calc
      _ ≤ ∑ _l ∈ range (n+1), (1:ℝ) := sum_le_sum fun l _ =>
        frob_rowColumn v hv _ _ (blocks_contract Z U hZ hU l).1 (blocks_contract Z U hZ hU (n-l)).2
      _ = _ := by simp

#print axioms exists_outer_coefficients
#print axioms matrixLayer_eq_outerLayer
#print axioms frob_matrixLayer
end
end BidiscBohr.SupportLayers
