import SCKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
namespace BidiscBohr.SC
noncomputable section

def Bounds.covers (b : Bounds) (z : ℝ) : Prop := (b.lo:ℝ) ≤ z ∧ z ≤ (b.hi:ℝ)
def Rect.covers (b : Rect) (z : ℂ) : Prop := b.x.covers z.re ∧ b.y.covers z.im
def Gauss.val (z : Gauss) : ℂ := ⟨z.re,z.im⟩

theorem covers_neg {b : Bounds} {z : ℝ} (h : b.covers z) : b.neg.covers (-z) := by
  simp only [Bounds.covers,Bounds.neg,Int.cast_neg] at *
  exact ⟨neg_le_neg h.2, neg_le_neg h.1⟩
theorem covers_add {a b : Bounds} {x y : ℝ} (u : a.covers x) (v : b.covers y) :
    (a.add b).covers (x+y) := by
  simp only [Bounds.covers,Bounds.add,Int.cast_add] at *
  exact ⟨add_le_add u.1 v.1,add_le_add u.2 v.2⟩
theorem covers_scale (n : ℤ) {a : Bounds} {x : ℝ} (h : a.covers x) :
    (a.scale n).covers ((n:ℝ)*x) := by
  unfold Bounds.scale
  split <;> rename_i hn
  · have hr : 0 ≤ (n:ℝ) := by exact_mod_cast hn
    exact ⟨by simpa using mul_le_mul_of_nonneg_left h.1 hr,by simpa using mul_le_mul_of_nonneg_left h.2 hr⟩
  · have hr : (n:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hn)
    exact ⟨by simpa using mul_le_mul_of_nonpos_left h.2 hr,by simpa using mul_le_mul_of_nonpos_left h.1 hr⟩
theorem rect_add {a b : Rect} {x y : ℂ} (u : a.covers x) (v : b.covers y) :
    (a.add b).covers (x+y) := ⟨covers_add u.1 v.1,covers_add u.2 v.2⟩
theorem rect_mul (z : Gauss) {a : Rect} {x : ℂ} (h : a.covers x) :
    (Rect.gmul z a).covers (z.val*x) := by
  constructor
  · simpa [Rect.gmul,Gauss.val,Complex.mul_re,sub_eq_add_neg] using
      covers_add (covers_scale z.re h.1) (covers_scale (-z.im) h.2)
  · simpa [Rect.gmul,Gauss.val,Complex.mul_im] using
      covers_add (covers_scale z.re h.2) (covers_scale z.im h.1)

private theorem co_bounds {a b n x : ℝ} {d : ℕ} {r : ℝ} (ha : 0≤a) (hb : 0≤b) (hn : 0<n)
    (hx : 0≤x) (hr : (L:ℝ)/(K:ℝ)≤r ∧ r≤(U:ℝ)/(K:ℝ))
    (h₁ : a^2*n*(K:ℝ)^(2*d) ≤ (W:ℝ)^2*x^2*(L:ℝ)^(2*d))
    (h₂ : (W:ℝ)^2*x^2*(U:ℝ)^(2*d) ≤ b^2*n*(K:ℝ)^(2*d)) :
    a ≤ (W:ℝ)*x*r^d/Real.sqrt n ∧ (W:ℝ)*x*r^d/Real.sqrt n ≤ b := by
  have hK : 0 < (K:ℝ) := by norm_num [K]
  have hL : 0 ≤ (L:ℝ) := by norm_num [L]
  have hU : 0 ≤ (U:ℝ) := by norm_num [U]
  have hW : 0 ≤ (W:ℝ) := by norm_num [W]
  have hlo := (div_le_iff₀ hK).mp hr.1
  have hhi := (le_div_iff₀ hK).mp hr.2
  have hp := pow_le_pow_left₀ hL hlo d
  have hq := pow_le_pow_left₀ (hL.trans hlo) hhi d
  have hsn := Real.sqrt_pos.mpr hn
  have hsn2 := Real.sq_sqrt hn.le
  have hinner1 : (a*Real.sqrt n*(K:ℝ)^d)^2 ≤ ((W:ℝ)*x*(L:ℝ)^d)^2 := by
    simpa only [mul_pow,hsn2,← pow_mul,Nat.mul_comm d 2] using h₁
  have hinner2 : ((W:ℝ)*x*(U:ℝ)^d)^2 ≤ (b*Real.sqrt n*(K:ℝ)^d)^2 := by
    simpa only [mul_pow,hsn2,← pow_mul,Nat.mul_comm d 2] using h₂
  have pl := ((sq_le_sq₀ (by positivity) (by positivity)).mp hinner1).trans
    (mul_le_mul_of_nonneg_left hp (mul_nonneg hW hx))
  have pu := (mul_le_mul_of_nonneg_left hq (mul_nonneg hW hx)).trans
    ((sq_le_sq₀ (by positivity) (by positivity)).mp hinner2)
  rw [mul_pow] at pl pu
  constructor
  · apply (le_div_iff₀ hsn).mpr
    apply (mul_le_mul_iff_left₀ (pow_pos hK d)).mp
    linear_combination pl
  · apply (div_le_iff₀ hsn).mpr
    apply (mul_le_mul_iff_left₀ (pow_pos hK d)).mp
    linear_combination pu

theorem coord_sound (x n : ℤ) (d : ℕ) (b : Bounds) (r : ℝ) (hn : 0<n)
    (hr : (L:ℝ)/(K:ℝ)≤r ∧ r≤(U:ℝ)/(K:ℝ)) (h : coordTest x n d b) :
    b.covers ((W:ℝ)*x*r^d/Real.sqrt (n:ℝ)) := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  by_cases hx : x<0
  · simp only [coordTest,if_pos hx,Bounds.neg] at h
    obtain ⟨a,b',c,e⟩ := h
    have ht : (-(b.hi:ℝ))^2*(n:ℝ)*(K:ℝ)^(2*d) ≤ (W:ℝ)^2*(-(x:ℝ))^2*(L:ℝ)^(2*d) := by
      simpa only [Int.cast_neg,neg_sq] using (show ((-b.hi:ℤ):ℝ)^2*(n:ℝ)*(K:ℝ)^(2*d) ≤ (W:ℝ)^2*(x:ℝ)^2*(L:ℝ)^(2*d) by exact_mod_cast c)
    have hz : (W:ℝ)^2*(-(x:ℝ))^2*(U:ℝ)^(2*d) ≤ (-(b.lo:ℝ))^2*(n:ℝ)*(K:ℝ)^(2*d) := by
      simpa only [Int.cast_neg,neg_sq] using (show (W:ℝ)^2*(x:ℝ)^2*(U:ℝ)^(2*d) ≤ ((-b.lo:ℤ):ℝ)^2*(n:ℝ)*(K:ℝ)^(2*d) by exact_mod_cast e)
    obtain ⟨u,v⟩ := co_bounds (by exact_mod_cast a) (by exact_mod_cast b') hn'
      (by exact_mod_cast (neg_nonneg.mpr hx.le)) hr ht hz
    simp only [mul_neg,neg_mul,neg_div] at u v
    exact ⟨by linarith,by linarith⟩
  · simp only [coordTest,if_neg hx] at h
    obtain ⟨a,b',c,e⟩ := h
    exact co_bounds (by exact_mod_cast a) (by exact_mod_cast b') hn'
      (by exact_mod_cast (le_of_not_gt hx)) hr (by exact_mod_cast c) (by exact_mod_cast e)

def scaledPhase (r : ℝ) (j k : ℕ) : ℂ :=
 let h := hnum j k
 ((W:ℝ)*r^(j+k)/Real.sqrt ((h.re^2+h.im^2:ℤ):ℝ) : ℝ) * h.val

theorem phase_sound (j k : ℕ) (r : ℝ)
    (hr : (L:ℝ)/(K:ℝ)≤r ∧ r≤(U:ℝ)/(K:ℝ)) (h : phaseTest j k) :
    (phaseBox j k).covers (scaledPhase r j k) := by
  unfold phaseTest at h
  dsimp only at h
  split at h
  · rw [h.2]
    simp [scaledPhase,h.1,Gauss.zero,Gauss.val,Rect.covers,Rect.zero,Bounds.zero,Bounds.covers]
  · obtain ⟨hn,hx,hy⟩ := h
    constructor
    · convert coord_sound _ _ _ _ r hn hr hx using 1
      simp only [scaledPhase,Gauss.val, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
    · convert coord_sound _ _ _ _ r hn hr hy using 1
      simp only [scaledPhase,Gauss.val, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
end
end BidiscBohr.SC
