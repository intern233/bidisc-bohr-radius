import SingularPinning

namespace Bohr135.Bootstrap
/-- The paper's t is the sum of both singular losses. This sum is controlled
with one copy of the Gram residual by using the trace before dividing. -/
theorem trace_loss_from_columns {δ p d₀ d₁ σ₀ σ₁ : ℝ}
    (hδ : δ<404/100000000) (hp : 414/1000≤p) (hq : p≤586/1000)
    (h0 : 0≤d₀) (h1 : 0≤d₁) (hres : 2*(7/2000)*(p*d₀+(1-p)*d₁)≤δ)
    (ha : 0≤σ₀) (ha' : σ₀≤1) (hb : 0≤σ₁) (hb' : σ₁≤1)
    (htrace : (1-σ₀^2)+(1-σ₁^2)=d₀+d₁) :
    998/1000 < σ₀ ∧ 998/1000 < σ₁ ∧
    (1-σ₀)+(1-σ₁) ≤ δ/(2*(414/1000)*(7/2000)*(1+998/1000)) := by
  have a0 : 0≤1-σ₀^2 := by have := pow_le_pow_left₀ ha ha' 2; linarith
  have b0 : 0≤1-σ₁^2 := by have := pow_le_pow_left₀ hb hb' 2; linarith
  have hsa := (singular_loss_from_columns hδ hp hq h0 h1 hres ha ha' (by linarith only [b0,htrace])).1
  have hsb := (singular_loss_from_columns hδ hp hq h0 h1 hres hb hb' (by linarith only [a0,htrace])).1
  refine ⟨hsa,hsb,(le_div_iff₀ (by norm_num)).mpr ?_⟩
  have wa := mul_le_mul_of_nonneg_right hp h0
  have wb := mul_le_mul_of_nonneg_right (show 414/1000≤1-p by linarith) h1
  have q0 := mul_le_mul_of_nonneg_left (show 1+998/1000≤1+σ₀ by linarith) (sub_nonneg.mpr ha')
  have q1 := mul_le_mul_of_nonneg_left (show 1+998/1000≤1+σ₁ by linarith) (sub_nonneg.mpr hb')
  linarith only [wa,wb,hres,q0,q1,htrace]

#print axioms trace_loss_from_columns
end Bohr135.Bootstrap
