import RadialFunctional
import SCReflectedSupport
open MeasureTheory Matrix Optim.BohrRadius Filter Set
open scoped ComplexOrder BigOperators Topology
namespace BidiscBohr.Support
open SC
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩
variable {F : ℂ × ℂ → M₂} {a : Fin 2 → Fin 2 → ℕ → ℕ → ℂ}
variable (hF : ∀ i j, AnalyticOn ℂ (fun p => F p i j) unitBidisc)
variable (ha : ∀ i j, HasBidiscCoefficients (fun p => F p i j) (a i j))
variable (hc : (F (0,0)).IsHermitian)

include hF ha hc in
theorem density_trace {σ : ℝ} (h₀ : 0≤σ) (h₁ : σ<1) :
    (∫ x : Torus 1, (density F σ x).trace.re ∂probability 1) = 2*(F (0,0)).trace.re := by
  let h (i : Fin 2) := density_continuous (T:=1) hF ha h₀ h₁ i i
  have H : Integrable (fun x : Torus 1 => ∑ i : Fin 2, density F σ x i i) (probability 1) :=
    (show Continuous _ from by fun_prop (disch := exact h _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ x : Torus 1, (∑ i : Fin 2, density F σ x i i).re ∂probability 1) = _
  rw [show (∫ x : Torus 1, (∑ i : Fin 2, density F σ x i i).re ∂probability 1)=(∫ x : Torus 1, ∑ i : Fin 2, density F σ x i i ∂probability 1).re from integral_re H]
  rw [integral_finsetSum Finset.univ (f:=fun i (x : Torus 1) => density F σ x i i) (fun i _ => (h i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp_rw [density_mean hF ha h₀ h₁,hc.eq,Matrix.add_apply]
  simp only [Finset.sum_add_distrib,Complex.add_re]
  change (F (0,0)).trace.re+(F (0,0)).trace.re=_
  ring

theorem totalMoment_continuous (A : ℕ → ℕ → ℕ → ℕ → ℂ) (r : ℝ) (a : Fin 2 → Fin 2 → ℕ → ℕ → ℂ) :
    Continuous (fun σ => totalMoment A r σ a) := by
  unfold totalMoment
  generalize simplex 12 = s
  induction s with
  | nil => exact continuous_const
  | cons p s ih =>
    apply Continuous.add _ ih
    unfold momentValue
    fun_prop

include hF ha hc in
theorem finite_linear_support (r : ℝ) (hr : (30282450:ℝ)/100000000≤r ∧ r≤(30282530:ℝ)/100000000)
    (hp : ∀ p∈unitBidisc, (F p+(F p).conjTranspose).PosSemidef) :
    (53919/1000000:ℝ)*(2*(F (0,0)).trace.re) ≤ totalMoment referenceProduct r 1 a := by
  have bound {σ : ℝ} (h₀ : 0≤σ) (h₁ : σ<1) :
      (53919/1000000:ℝ)*(2*(F (0,0)).trace.re) ≤ totalMoment referenceProduct r σ a := by
    have h := unitChar_truncated_support hF ha h₀ h₁ r hr hp
    rwa [density_trace hF ha hc h₀ h₁,truncated_integral hF ha hc h₀ h₁] at h
  apply ge_of_tendsto ((totalMoment_continuous referenceProduct r a).tendsto' (1:ℝ) _ rfl |>.mono_left (nhdsWithin_le_nhds (s:=Set.Iio 1)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))] with σ hs hs'
  exact bound hs'.le hs

#print axioms finite_linear_support
end
end BidiscBohr.Support
