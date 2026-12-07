import SquareExposure
import GermCalc
import NormalizedFinite

open Optim.BohrRadius Bidisc.CoeffGram Finset
open scoped BigOperators ComplexConjugate
namespace BidiscBohr.Strict
noncomputable section

def signed (ω : ℕ → ℕ → ℂ) (r : ℝ) (N : ℕ) (a : Coeff) : ℂ :=
  ∑ j ∈ range (N+1), ∑ k ∈ range (N+1), ω j k*a j k*(r:ℂ)^(j+k)

private theorem signed_add (ω : Coeff) (r : ℝ) (N : ℕ) (a b : Coeff) :
    signed ω r N (fun j k => a j k+b j k) = signed ω r N a + signed ω r N b := by
  simp [signed,mul_add,add_mul,sum_add_distrib]

private theorem signed_mul (ω : Coeff) (r : ℝ) (N : ℕ) (a : Coeff) (t : ℂ) :
    signed ω r N (fun j k => t*a j k) = t*signed ω r N a := by
  unfold signed
  simp only [Finset.mul_sum]
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro k _; ring

theorem signed_constant (ω : Coeff) (h0 : ω 0 0=1) (r : ℝ) (N : ℕ) (t : ℂ) :
    signed ω r N (constCoeff t) = t := by
  simp [signed,constCoeff,Prod.mk.injEq,ite_and,Finset.sum_ite_eq',h0,Finset.mem_range]

theorem signed_le_majorant (ω : Coeff) (hω : ∀ j k, ‖ω j k‖=1) (r : ℝ) (hr : 0≤r) (N : ℕ) (a : Coeff) :
    ‖signed ω r N a‖ ≤ finiteMajorant a r N := by
  unfold signed finiteMajorant
  apply le_trans (norm_sum_le ..)
  apply sum_le_sum; intro j _
  apply le_trans (norm_sum_le ..)
  apply sum_le_sum; intro k _
  simp [norm_mul,norm_pow,hω,Complex.norm_real,abs_of_nonneg hr]

/-- A norm-one coefficient functional is contractive on the bounded analytic ball. -/
theorem signed_le_bound {f : ℂ × ℂ → ℂ} {a ω : Coeff} {r B : ℝ} (hAdm : IsBohrAdmissible r)
    (hr : 0≤r) (hω : ∀ j k, ‖ω j k‖=1) (N : ℕ) (hf : AnalyticOn ℂ f unitBidisc)
    (ha : HasBidiscCoefficients f a) (hB : 0<B) (hF : ∀ p∈unitBidisc, ‖f p‖≤B) :
    (signed ω r N a).re≤B := by
  let t : ℂ := (B:ℂ)⁻¹
  have ht : ‖t‖=B⁻¹ := by simp [t,Complex.norm_real,abs_of_pos hB]
  have hs : IsSchur (fun p => t*f p) := by
    refine ⟨analyticOn_const.mul hf,fun p hp => ?_⟩
    rw [norm_mul,ht,inv_mul_le_one₀ hB]
    exact hF p hp
  have hb := (signed_le_majorant ω hω r hr N (fun j k => t*a j k)).trans
    (hAdm _ _ hs (germ_scale ha t) N)
  rw [signed_mul,norm_mul,ht,inv_mul_le_one₀ hB] at hb
  exact (Complex.re_le_norm _).trans hb

/-- At every admissible radius, the deficit of the signed coefficient sum of
f² is at most four times the deficit of f, for a common supporting phase. -/
theorem square_functional {f : ℂ × ℂ → ℂ} {a b ω : Coeff} {r : ℝ} (hr : 0≤r)
    (hAdm : IsBohrAdmissible r) (hω : ∀ j k, ‖ω j k‖=1) (h0 : ω 0 0=1)
    (hf : IsSchur f) (ha : HasBidiscCoefficients f a)
    (hb : HasBidiscCoefficients (fun p => f p ^ 2) b) (N : ℕ) :
    1-(signed ω r N b).re ≤ 4*(1-(signed ω r N a).re) := by
  apply square_cost
  intro t ht
  let d (p : ℂ × ℂ) := 3+(-4:ℂ)*f p + f p^2
  let A (j k : ℕ) := constCoeff 3 j k+(-4:ℂ)*a j k+b j k
  have hD : HasBidiscCoefficients d A :=
    germ_add (germ_add (germ_const 3) (germ_scale ha (-4))) hb
  let g (p : ℂ × ℂ) := 1+(-(t:ℂ))*d p
  have hg : AnalyticOn ℂ g unitBidisc :=
    analyticOn_const.add (analyticOn_const.mul ((analyticOn_const.add (analyticOn_const.mul hf.1)).add (hf.1.pow 2)))
  have hh := signed_le_bound hAdm hr hω N hg (germ_add (germ_const 1) (germ_scale hD (-(t:ℂ))))
    (by positivity : 0<1+32*t^2) (fun p hp => by
       have he := disc_test (hf.2 p hp) ht.le
       convert he using 2 <;> unfold g d defectPoly <;> ring)
  simp only [signed_add,signed_constant _ h0,signed_mul,A] at hh
  convert hh using 2 <;> ring

end
end BidiscBohr.Strict
