import AxisBase

namespace Bohr135.Axis
/-- A real interval encoded by integer endpoints in units of 2^-90. -/
structure Fixed where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq

namespace Fixed

def S : ℤ := 2^90
def Inside (A : Fixed) (x : ℝ) := (A.lo:ℝ)≤(S:ℝ)*x ∧ (S:ℝ)*x≤(A.hi:ℝ)

def GoodAdd (A B Z : Fixed) := Z.lo≤A.lo+B.lo ∧ A.hi+B.hi≤Z.hi
def GoodSub (A B Z : Fixed) := Z.lo≤A.lo-B.hi ∧ A.hi-B.lo≤Z.hi
def Corner (Z : Fixed) (x y : ℤ) := Z.lo*S≤x*y ∧ x*y≤Z.hi*S
def GoodMul (A B Z : Fixed) := Corner Z A.lo B.lo ∧ Corner Z A.hi B.lo ∧
  Corner Z A.lo B.hi ∧ Corner Z A.hi B.hi
def GoodRecip (A Z : Fixed) := 0<A.lo ∧ Z.lo*A.hi≤S^2 ∧ S^2≤Z.hi*A.lo
def GoodSqrt (A Z : Fixed) := 0≤Z.hi ∧ (Z.lo≤0 ∨ Z.lo^2≤S*A.lo) ∧ S*A.hi≤Z.hi^2

theorem add_sound {A B Z : Fixed} {x y : ℝ} (h : GoodAdd A B Z)
    (ha : Inside A x) (hb : Inside B y) : Inside Z (x+y) := by
  have hl : (Z.lo:ℝ)≤(A.lo:ℝ)+B.lo := by exact_mod_cast h.1
  have hu : (A.hi:ℝ)+B.hi≤Z.hi := by exact_mod_cast h.2
  constructor <;> linarith only [hl,hu,ha.1,ha.2,hb.1,hb.2]

theorem sub_sound {A B Z : Fixed} {x y : ℝ} (h : GoodSub A B Z)
    (ha : Inside A x) (hb : Inside B y) : Inside Z (x-y) := by
  have hl : (Z.lo:ℝ)≤(A.lo:ℝ)-B.hi := by exact_mod_cast h.1
  have hu : (A.hi:ℝ)-B.lo≤Z.hi := by exact_mod_cast h.2
  constructor <;> linarith only [hl,hu,ha.1,ha.2,hb.1,hb.2]

private theorem interpolate {x a b M m t : ℝ} (hx : a≤x) (hx' : x≤b)
    (ha : m≤a*t ∧ a*t≤M) (hb : m≤b*t ∧ b*t≤M) : m≤x*t ∧ x*t≤M := by
  by_cases ht : 0≤t
  · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_right hx ht),(mul_le_mul_of_nonneg_right hx' ht).trans hb.2⟩
  · exact ⟨hb.1.trans (mul_le_mul_of_nonpos_right hx' (le_of_not_ge ht)),
      (mul_le_mul_of_nonpos_right hx (le_of_not_ge ht)).trans ha.2⟩

theorem mul_sound {A B Z : Fixed} {x y : ℝ} (h : GoodMul A B Z)
    (ha : Inside A x) (hb : Inside B y) : Inside Z (x*y) := by
  have cv (a b : ℤ) (hh : Corner Z a b) :
      (Z.lo:ℝ)*S≤(a:ℝ)*b ∧ (a:ℝ)*b≤(Z.hi:ℝ)*S := by
    exact ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have lo := interpolate ha.1 ha.2 (cv _ _ h₁) (cv _ _ h₂)
  have hi := interpolate ha.1 ha.2 (cv _ _ h₃) (cv _ _ h₄)
  rw [mul_comm ((S:ℝ)*x) _] at lo hi
  have hxy := interpolate hb.1 hb.2 lo hi
  have sp : (0:ℝ)<(S:ℝ) := by norm_num [S]
  constructor
  · apply (le_of_mul_le_mul_right (a:=(S:ℝ)) _ sp)
    nlinarith only [hxy.1]
  · apply (le_of_mul_le_mul_right (a:=(S:ℝ)) _ sp)
    nlinarith only [hxy.2]

theorem sqrt_sound {A Z : Fixed} {x : ℝ} (hx : 0≤x) (h : GoodSqrt A Z)
    (ha : Inside A x) : Inside Z (Real.sqrt x) := by
  have hs : 0≤(S:ℝ) := by norm_num [S]
  have hU : (S:ℝ)*A.hi≤(Z.hi:ℝ)^2 := by exact_mod_cast h.2.2
  have hZ : 0≤(Z.hi:ℝ) := by exact_mod_cast h.1
  have hsq : Real.sqrt x^2 = x := Real.sq_sqrt hx
  constructor
  · rcases h.2.1 with hL|hL
    · exact (show (Z.lo:ℝ)≤0 by exact_mod_cast hL).trans (mul_nonneg hs (Real.sqrt_nonneg _))
    · have hl : (Z.lo:ℝ)^2≤(S:ℝ)*A.lo := by exact_mod_cast hL
      exact le_of_sq_le_sq (by rw [mul_pow,hsq]; nlinarith only [hl,mul_le_mul_of_nonneg_left ha.1 hs])
        (mul_nonneg hs (Real.sqrt_nonneg _))
  · apply le_of_sq_le_sq _ hZ
    rw [mul_pow,hsq]
    nlinarith only [hU,mul_le_mul_of_nonneg_left ha.2 hs]

theorem recip_sound {A Z : Fixed} {x : ℝ} (h : GoodRecip A Z) (ha : Inside A x) :
    Inside Z x⁻¹ := by
  have hs : 0<(S:ℝ) := by norm_num [S]
  have hl : 0<(A.lo:ℝ) := by exact_mod_cast h.1
  have hL : (Z.lo:ℝ)*A.hi≤(S:ℝ)^2 := by exact_mod_cast h.2.1
  have hU : (S:ℝ)^2≤(Z.hi:ℝ)*A.lo := by exact_mod_cast h.2.2
  have hx : 0<x := pos_of_mul_pos_right (hl.trans_le ha.1) hs.le
  have sz : 0≤(Z.hi:ℝ) := le_of_lt (pos_of_mul_pos_left ((sq_pos_of_pos hs).trans_le hU) hl.le)
  constructor
  · rw [← div_eq_mul_inv,le_div_iff₀ hx]
    by_cases hz : 0≤(Z.lo:ℝ)
    · apply (le_of_mul_le_mul_left _ hs)
      nlinarith only [hL,mul_le_mul_of_nonneg_left ha.2 hz]
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hz) hx.le).trans hs.le
  · rw [← div_eq_mul_inv,div_le_iff₀ hx]
    apply (le_of_mul_le_mul_left _ hs)
    nlinarith only [hU,mul_le_mul_of_nonneg_left ha.1 sz]

end Fixed
end Bohr135.Axis
