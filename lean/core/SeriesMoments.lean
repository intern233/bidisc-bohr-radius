import MixedMoments
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Exact Fourier moments of any absolutely summable torus series.
This also treats reflected series such as the adjoint of an analytic density. -/
open MeasureTheory AddCircle
open scoped ComplexConjugate BigOperators
namespace BidiscBohr.Support
noncomputable section
variable {T : ℝ} [Fact (0<T)]
abbrev Torus (T : ℝ) := AddCircle T × AddCircle T
def probability (T : ℝ) [Fact (0<T)] : Measure (Torus T) :=
  (@haarAddCircle T _).prod (@haarAddCircle T _)
instance : IsProbabilityMeasure (probability T) := by unfold probability; infer_instance

def character (a b : ℤ) (x : Torus T) : ℂ := wave a b x.1 x.2

theorem char_cont (a b : ℤ) : Continuous (character (T:=T) a b) :=
  ((fourier a).continuous.comp continuous_fst).mul ((fourier b).continuous.comp continuous_snd)

theorem char_norm (a b : ℤ) (x : Torus T) : ‖character a b x‖=1 := by
  change ‖fourier a x.1 * fourier b x.2‖=1
  rw [norm_mul,show ‖fourier a x.1‖=1 from Circle.norm_coe _,show ‖fourier b x.2‖=1 from Circle.norm_coe _,one_mul]

theorem char_add (a b c d : ℤ) (x : Torus T) :
    character a b x * character c d x = character (a+c) (b+d) x := by
  simp only [character,wave,fourier_add]; ring

theorem char_moment (a b : ℤ) :
    (∫ x : Torus T, character a b x ∂probability T) = if a=0 ∧ b=0 then 1 else 0 := by
  have i : Integrable (character a b) (probability T) := (char_cont (T:=T) a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [probability,integral_prod _ i]
  exact mean_wave a b

theorem series_moment {ι : Type*} [Countable ι] (c : ι → ℂ) (p q : ι → ℤ) (a b : ℤ)
    (hc : Summable (fun i => ‖c i‖)) :
    (∫ x : Torus T, character a b x * (∑' i, c i * character (p i) (q i) x) ∂probability T) =
      ∑' i, if a+p i=0 ∧ b+q i=0 then c i else 0 := by
  let f (i : ι) (x : Torus T) := c i * character (a+p i) (b+q i) x
  have fint (i : ι) : Integrable (f i) (probability T) :=
    (continuous_const.mul (char_cont _ _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have fsum : Summable (fun i => ∫ x, ‖f i x‖ ∂probability T) := by
    simpa [f,norm_mul,char_norm,Measure.real] using hc
  have he (x : Torus T) : character a b x * (∑' i, c i * character (p i) (q i) x) = ∑' i, f i x := by
    rw [← tsum_mul_left]
    apply tsum_congr; intro i
    dsimp [f]; rw [mul_left_comm,char_add]
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm fint fsum]
  apply tsum_congr; intro i
  rw [show (∫ x, f i x ∂probability T) = c i * (∫ x : Torus T, character (a+p i) (b+q i) x ∂probability T) from integral_const_mul _ _,char_moment]
  split <;> simp_all

/-- All mixed moments vanish, without restricting the analytic series to a finite polynomial. -/
theorem mixed_series {ι : Type*} [Countable ι] (c : ι → ℂ) (p q : ι → ℕ) (a b : ℤ)
    (hc : Summable (fun i => ‖c i‖)) (hm : (a<0 ∧ 0<b) ∨ (0<a ∧ b<0)) :
    (∫ x : Torus T, character a b x * (∑' i, c i * character (p i) (q i) x) ∂probability T) = 0 ∧
    (∫ x : Torus T, character a b x * (∑' i, c i * character (-(p i:ℤ)) (-(q i:ℤ)) x) ∂probability T) = 0 := by
  have hp (i : ι) : ¬(a+(p i:ℤ)=0 ∧ b+(q i:ℤ)=0) := by rcases hm with h|h <;> omega
  have hn (i : ι) : ¬(a+ -(p i:ℤ)=0 ∧ b+ -(q i:ℤ)=0) := by rcases hm with h|h <;> omega
  constructor <;> rw [series_moment _ _ _ _ _ hc] <;> simp [hp,hn]

#print axioms series_moment
#print axioms mixed_series
end
end BidiscBohr.Support
