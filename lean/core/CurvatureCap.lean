import ModelPolynomial
import CurveCheck

namespace BidiscBohr.IntPoly

theorem realBox (a b q : ℤ) (hq : 0<q) (p : P) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let B := box a b q p
    (qLower B:ℝ) ≤ ev (((a:ℝ)+b*t)/q) p ∧ ev (((a:ℝ)+b*t)/q) p ≤ (qUpper B:ℝ) := by
  obtain ⟨hd,hl,hh⟩ := box_ok a b q hq p ht
  let B := box a b q p
  change 0<B.2.2 at hd
  have hreal : 0<(B.2.2:ℝ) := by exact_mod_cast hd
  simp only [qLower,qUpper,Rat.cast_div,Rat.cast_intCast]
  exact ⟨(div_le_iff₀ hreal).2 (by simpa [mul_comm] using hl),
    (le_div_iff₀ hreal).2 (by simpa [mul_comm] using hh)⟩

private theorem rootCap {m E d L H V U : ℝ} (hm : 0<m)
    (hne : E=4*m^3*d) (hf : L≤m^2 ∧ m^2≤H) (hN : E≤V)
    (hc : (0≤U ∧ (V≤0 ∨ (0≤L ∧ V^2 ≤ 16*U^2*L^3))) ∨
      (U<0 ∧ V≤0 ∧ 0≤H ∧ 16*U^2*H^3 ≤ V^2)) : d ≤ U := by
  have M : 0<4*m^3 := by positivity
  apply (mul_le_mul_iff_right₀ M).mp
  rw [←hne]
  rcases hc with ⟨hU,h⟩ | ⟨hU,hv,_,hp⟩
  · rcases h with h | ⟨hl,hq⟩
    · exact hN.trans (h.trans (mul_nonneg M.le hU))
    · have hh := pow_le_pow_left₀ hl hf.1 3
      have hh' := mul_le_mul_of_nonneg_left hh (show 0≤16*U^2 by positivity)
      have hh2 : V^2 ≤ (4*m^3*U)^2 := by linarith only [hq,hh']
      exact hN.trans (le_of_sq_le_sq hh2 (mul_nonneg M.le hU))
  · have hh := pow_le_pow_left₀ (sq_nonneg m) hf.2 3
    have hh' := mul_le_mul_of_nonneg_left hh (show 0≤16*U^2 by positivity)
    have hq : (-(4*m^3*U))^2 ≤ (-V)^2 := by linarith only [hp,hh']
    have he := le_of_sq_le_sq hq (neg_nonneg.mpr hv)
    linarith only [hN,he]

theorem modelCap (j k : ℕ) (hn : j+k≠0) {θ t : ℝ} (hs : Real.sin θ ≠ 0) (hc : Real.cos θ ≠ 0)
    (a b q : ℤ) (hq : 0<q) (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : Real.cos θ=((a:ℝ)+b*t)/q)
    {F N : P} (hF : ev (Real.cos θ) F = (symMagnitude j k θ)^2)
    (hN : ev (Real.cos θ) N = 4*(symMagnitude j k θ)^3*symMagnitudeDD j k θ)
    {u : ℚ} (hu : capOK (box a b q F) (box a b q N) u) : symMagnitudeDD j k θ ≤ (u:ℝ) := by
  have f := realBox a b q hq F ht
  have v := (realBox a b q hq N ht).2
  rw [←hx,hF] at f
  rw [←hx] at v
  apply rootCap (symMagnitude_pos j k hn θ hs hc) hN f v
  rcases hu with ⟨p,q⟩ | ⟨p,q,s,v⟩
  · left; constructor
    · exact_mod_cast p
    · rcases q with h | ⟨h1,h2⟩
      · left; exact_mod_cast h
      · right; constructor <;> exact_mod_cast ‹_›
  · right; exact ⟨by exact_mod_cast p,by exact_mod_cast q,by exact_mod_cast s,by exact_mod_cast v⟩

end BidiscBohr.IntPoly
