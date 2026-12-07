import AnchorTransfer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

namespace BidiscBohr.Anchor

theorem actual_solves (p : Params) (θ r : ℝ)
    (ha : (p.a:ℝ) = p.d*r*Real.cos θ) (hb : (p.b:ℝ) = p.d*r*Real.sin θ)
    (he : (p.e:ℝ) = p.d*r^2) :
    Solves p (fun j k => (scaled r θ p.scale j k).re) (forceX p) ∧
    Solves p (fun j k => (scaled r θ p.scale j k).im) (forceY p) := by
  constructor
  all_goals
    intro j k
    have hraw := scaled_recurrence θ r p.scale j k
  · have h := congrArg Complex.re hraw
    have hl : (left (scaled r θ p.scale) j k).re =
        left (fun u v => (scaled r θ p.scale u v).re) j k := by by_cases j=0 <;> simp [left, *]
    have hv : (down (scaled r θ p.scale) j k).re =
        down (fun u v => (scaled r θ p.scale u v).re) j k := by by_cases k=0 <;> simp [down, *]
    have hg : (diag (scaled r θ p.scale) j k).re =
        diag (fun u v => (scaled r θ p.scale u v).re) j k := by by_cases j=0 ∨ k=0 <;> simp [diag, *]
    by_cases hn : j+k=1 <;> by_cases hm : j=1 ∧ k=1 <;>
      simp [hn,hm,forceX,Original.phase,Complex.mul_re,Complex.mul_im,
        ← Complex.ofReal_pow, ← Complex.ofReal_cos,← Complex.ofReal_sin,hl,hv,hg] at h ⊢ <;>
      rw [ha,he] <;> first | linear_combination (p.d:ℝ)*h | (simp [left,down,diag] at h ⊢; linear_combination (p.d:ℝ)*h)
  · have h := congrArg Complex.im hraw
    have hl : (left (scaled r θ p.scale) j k).im =
        left (fun u v => (scaled r θ p.scale u v).im) j k := by by_cases j=0 <;> simp [left, *]
    have hv : (down (scaled r θ p.scale) j k).im =
        down (fun u v => (scaled r θ p.scale u v).im) j k := by by_cases k=0 <;> simp [down, *]
    have hg : (diag (scaled r θ p.scale) j k).im =
        diag (fun u v => (scaled r θ p.scale u v).im) j k := by by_cases j=0 ∨ k=0 <;> simp [diag, *]
    by_cases hn : j+k=1 <;> by_cases hm : j=1 ∧ k=1 <;>
      simp [hn,hm,forceY,Original.phase,Complex.mul_re,Complex.mul_im,
        ← Complex.ofReal_pow, ← Complex.ofReal_cos,← Complex.ofReal_sin,hl,hv,hg] at h ⊢ <;>
      simp only [ha,hb,he] <;> first | linear_combination (p.d:ℝ)*h | (simp [left,down,diag] at h ⊢; linear_combination (p.d:ℝ)*h)

theorem double_arctan_coordinates (t : ℝ) :
    Real.cos (2*Real.arctan t) = (1-t^2)/(1+t^2) ∧
    Real.sin (2*Real.arctan t) = 2*t/(1+t^2) := by
  constructor
  · rw [Real.cos_two_mul,Real.cos_sq_arctan]
    field_simp
    ring
  · rw [Real.sin_two_mul,Real.sin_arctan,Real.cos_arctan]
    have h : 0<1+t^2 := by positivity
    field_simp [Real.sqrt_ne_zero'.mpr h]
    simp [Real.sq_sqrt h.le]

end BidiscBohr.Anchor
