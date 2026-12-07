import Bootstrap

/-! The two-channel mass and singular-value estimates from page seven. -/
namespace Bohr135.Bootstrap

/-- A direct two-dimensional Cauchy–Schwarz argument pins both channel masses
from the squared column residual. The predicted columns have total mass 1.0002. -/
theorem column_mass_interval {δ p a b c d : ℝ}
    (hδ : δ < 404/100000000)
    (h0 : a^2=p) (h1 : b^2=1-p)
    (h2 : c^2=4001/10000 + (1/5)*p) (h3 : d^2=6001/10000-(1/5)*p)
    (hres : (a-c)^2+(b-d)^2 ≤ 2300*δ/2) : 414/1000 < p ∧ p < 586/1000 := by
  have hdiff : (a-c)*(a+c)-(b-d)*(b+d) = 8/5*(p-1/2) := by
    nlinarith only [h0,h1,h2,h3]
  have hsum : (a+c)^2+(b+d)^2 ≤ 40004/10000 := by
    nlinarith only [h0,h1,h2,h3,sq_nonneg (a-c),sq_nonneg (b-d)]
  have hCS : ((a-c)*(a+c)-(b-d)*(b+d))^2 ≤
        ((a-c)^2+(b-d)^2)*((a+c)^2+(b+d)^2) := by
    nlinarith only [sq_nonneg ((a-c)*(b+d)+(b-d)*(a+c))]
  have htotal := hCS.trans (mul_le_mul hres hsum
    (by positivity) ((by positivity : 0≤(a-c)^2+(b-d)^2).trans hres))
  rw [hdiff] at htotal
  constructor
  · by_contra! h
    have hsq := mul_self_le_mul_self (show 0≤(86/1000:ℝ) by norm_num)
      (show (86/1000:ℝ) ≤ 1/2-p by linarith)
    nlinarith only [hδ,htotal,hsq]
  · by_contra! h
    have hsq := mul_self_le_mul_self (show 0≤(86/1000:ℝ) by norm_num)
      (show (86/1000:ℝ) ≤ p-1/2 by linarith)
    nlinarith only [hδ,htotal,hsq]

/-- The Euclidean column-norm residual is bounded directly by the prediction
error for columns of any normed additive group. -/
theorem column_mass_from_vectors {A : Type*} [SeminormedAddCommGroup A]
    (x₀ x₁ y₀ y₁ : A) {δ p : ℝ} (hδ : δ < 404/100000000)
    (h0 : ‖x₀‖^2=p) (h1 : ‖x₁‖^2=1-p)
    (h2 : ‖y₀‖^2=4001/10000+(1/5)*p) (h3 : ‖y₁‖^2=6001/10000-(1/5)*p)
    (hres : ‖x₀-y₀‖^2+‖x₁-y₁‖^2 ≤ 2300*δ/2) : 414/1000<p ∧ p<586/1000 := by
  apply column_mass_interval hδ h0 h1 h2 h3
  have hg (x y : A) : (‖x‖-‖y‖)^2 ≤ ‖x-y‖^2 := by
    rw [← sq_abs (‖x‖-‖y‖)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) _
  exact (add_le_add (hg _ _) (hg _ _)).trans hres

/-- The two defects are the diagonal entries of I−T*T. The remaining
squared minimum singular-value defect is at most their trace. -/
theorem singular_loss_from_columns {δ p d₀ d₁ σ : ℝ}
    (hδ : δ < 404/100000000) (hp : 414/1000 ≤ p) (hq : p ≤ 586/1000)
    (h0 : 0≤d₀) (h1 : 0≤d₁)
    (hres : 2*(7/2000)*(p*d₀+(1-p)*d₁) ≤ δ)
    (hsig : 0≤σ) (hcontr : σ≤1) (htrace : 1-σ^2 ≤ d₀+d₁) :
    998/1000 < σ ∧ 1-σ ≤ δ / (2*(414/1000)*(7/2000)*(1+998/1000)) := by
  have h0' := mul_le_mul_of_nonneg_right hp h0
  have h1' := mul_le_mul_of_nonneg_right (show 414/1000 ≤ 1-p by linarith) h1
  have hdef : 2*(414/1000)*(7/2000)*(1-σ^2) ≤ δ := by
    linarith only [h0',h1',hres,htrace]
  have hsig' : 998/1000 < σ := by
    by_contra! h
    have hs := mul_self_le_mul_self hsig h
    nlinarith only [hδ,hdef,hs]
  refine ⟨hsig', ?_⟩
  apply (le_div_iff₀ (by norm_num)).mpr
  have hs := mul_le_mul_of_nonneg_left (show 1+998/1000 ≤ 1+σ by linarith) (sub_nonneg.mpr hcontr)
  linarith only [hdef,hs]

#print axioms column_mass_from_vectors
#print axioms column_mass_interval
#print axioms singular_loss_from_columns
end Bohr135.Bootstrap
