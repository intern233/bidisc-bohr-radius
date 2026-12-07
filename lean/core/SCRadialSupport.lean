import SCMixedIntegral
import SCReferenceLower
import RadialMoments
open MeasureTheory Matrix Optim.BohrRadius Optim.BohrRadius.PositiveReal
open scoped ComplexOrder ComplexConjugate BigOperators
namespace BidiscBohr.SC
open TorusCertificate Support
noncomputable section
variable {T : ℝ} [Fact (0<T)]
variable {F : ℂ × ℂ → M} {a : Fin 2 → Fin 2 → ℕ → ℕ → ℂ}
variable (hF : ∀ i j, AnalyticOn ℂ (fun p => F p i j) unitBidisc)
variable (ha : ∀ i j, HasBidiscCoefficients (fun p => F p i j) (a i j))
variable {σ : ℝ} (h₀ : 0≤σ) (h₁ : σ<1)

include hF ha h₀ h₁ in
theorem radial_mixed_correction :
    (∫ x : Torus T, pairing (mixedSymbol (node1 x) (node2 x)) (density F σ x) ∂probability T)=0 :=
 mixed_symbol_integral (density_continuous hF ha h₀ h₁) (density_mixed hF ha h₀ h₁)

private theorem listCont {A B : Type*} [TopologicalSpace B] [AddCommMonoid B] [ContinuousAdd B]
    (l : List A) (f : A → Torus T → B) (h : ∀ i, Continuous (f i)) :
    Continuous (fun x => (l.map (fun i => f i x)).sum) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih => exact (h a).add ih

@[local fun_prop] private theorem node1_cont : Continuous (node1 (T:=T)) := (_root_.fourier 1).continuous.comp continuous_fst
@[local fun_prop] private theorem node2_cont : Continuous (node2 (T:=T)) := (_root_.fourier 1).continuous.comp continuous_snd

private theorem symbol_continuous (A : ℕ → ℕ → ℕ → ℕ → ℂ) (r : ℝ) (ch : ℕ) :
    Continuous (fun x : Torus T => trueChannel A r ch (node1 x) (node2 x)) := by
  apply listCont
  intro k
  dsimp only [zr,zi]
  fun_prop (disch := first | exact node1_cont | exact node2_cont)

private theorem mixed_continuous (ch : ℕ) : Continuous (fun x : Torus T => mixedChannel ch (node1 x) (node2 x)) := by
  unfold mixedChannel
  apply Continuous.div_const
  apply listCont
  intro i
  dsimp only [expression]
  split <;> fun_prop (disch := first | exact node1_cont | exact node2_cont)

private theorem matrix_cont {g : Fin 4 → Torus T → ℝ} (hg : ∀ ch, Continuous (g ch)) (i j : Fin 2) :
    Continuous (fun x => channelMatrix (fun ch => g ch x) i j) := by
  fin_cases i <;> fin_cases j <;> simp only [channelMatrix,realHerm,Matrix.of_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one] <;> fun_prop (disch := exact hg _)

private theorem pair_cont {A B : Torus T → M}
    (hA : ∀ i j, Continuous (fun x => A x i j)) (hB : ∀ i j, Continuous (fun x => B x i j)) :
    Continuous (fun x => pairing (A x) (B x)) := by
  change Continuous (fun x => (∑ i : Fin 2, ∑ j : Fin 2, A x j i * B x j i).re)
  fun_prop (disch := first | exact hA _ _ | exact hB _ _)

private theorem int_of_cont {B : Type*} [NormedAddCommGroup B]
    {f : Torus T → B} (hf : Continuous f) : Integrable f (probability T) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

include hF ha h₀ h₁ in
theorem radial_truncated_support_at (f : Torus T → Torus T) (hf : Continuous f)
    (hm : (∫ x : Torus T, pairing (mixedSymbol (node1 (f x)) (node2 (f x))) (density F σ x) ∂probability T)=0) (r : ℝ)
    (hr : (30282450:ℝ)/100000000≤r ∧ r≤(30282530:ℝ)/100000000)
    (hpos : ∀ p∈unitBidisc, (F p+(F p).conjTranspose).PosSemidef) :
    (53919/1000000:ℝ)*(∫ x : Torus T, (density F σ x).trace.re ∂probability T) ≤
      ∫ x : Torus T, pairing (truncatedSymbol referenceProduct r (node1 (f x)) (node2 (f x))) (density F σ x) ∂probability T := by
  let A (x : Torus T) := truncatedSymbol referenceProduct r (node1 (f x)) (node2 (f x))
  let Cc (x : Torus T) := mixedSymbol (node1 (f x)) (node2 (f x))
  let P := density (T:=T) F σ
  have hA (i j : Fin 2) : Continuous (fun x => A x i j) := matrix_cont (fun ch => (symbol_continuous referenceProduct r ch).comp hf) i j
  have hC (i j : Fin 2) : Continuous (fun x => Cc x i j) := matrix_cont (fun ch => (mixed_continuous ch).comp hf) i j
  have hP (i j : Fin 2) : Continuous (fun x => P x i j) := density_continuous hF ha h₀ h₁ i j
  exact integrated_support (probability T) A Cc P _ (Filter.Eventually.of_forall (density_positive hpos h₀ h₁))
    (Filter.Eventually.of_forall fun x => reference_truncated_lift_psd r _ _ hr (Circle.norm_coe _) (Circle.norm_coe _))
    (int_of_cont (pair_cont hA hP)) (int_of_cont (pair_cont hC hP))
    (int_of_cont (show Continuous (fun x : Torus T => (∑ i, P x i i).re) by fun_prop (disch := exact hP _ _)))
    hm

include hF ha h₀ h₁ in
theorem radial_truncated_support (r : ℝ)
    (hr : (30282450:ℝ)/100000000≤r ∧ r≤(30282530:ℝ)/100000000)
    (hpos : ∀ p∈unitBidisc, (F p+(F p).conjTranspose).PosSemidef) :
    (53919/1000000:ℝ)*(∫ x : Torus T, (density F σ x).trace.re ∂probability T) ≤
      ∫ x : Torus T, pairing (truncatedSymbol referenceProduct r (node1 x) (node2 x)) (density F σ x) ∂probability T :=
  radial_truncated_support_at hF ha h₀ h₁ id continuous_id (radial_mixed_correction hF ha h₀ h₁) r hr hpos

#print axioms radial_mixed_correction
#print axioms radial_truncated_support
end
end BidiscBohr.SC
