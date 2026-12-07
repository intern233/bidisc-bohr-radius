import FixedEvaluator
namespace Bohr135.Axis.Fixed
open Bohr135.Axis
variable {A B : Fixed} {x y : ℝ}

theorem plus_mem (ha : Inside A x) (hb : Inside B y) : Inside (plus A B) (x+y) :=
  add_sound ⟨le_refl _,le_refl _⟩ ha hb

theorem minus_mem (ha : Inside A x) (hb : Inside B y) : Inside (minus A B) (x-y) :=
  sub_sound ⟨le_refl _,le_refl _⟩ ha hb

theorem times_mem (ha : Inside A x) (hb : Inside B y) : Inside (times A B) (x*y) :=
  mul_sound (times_ok A B) ha hb

theorem neg_mem (h : Inside A x) : Inside (neg A) (-x) := by
  unfold Inside neg
  push_cast
  constructor <;> linarith only [h.1,h.2]

theorem point_mem (n : ℤ) : Inside (point n) (n:ℝ) := by
  unfold Inside point
  push_cast
  constructor <;> linarith

theorem intersection_mem (ha : Inside A x) (hb : Inside B x) : Inside (intersection A B) x := by
  unfold Inside intersection
  push_cast
  exact ⟨max_le ha.1 hb.1,le_min ha.2 hb.2⟩

theorem max_mem (ha : Inside A x) (hb : Inside B y) : Inside (maximum A B) (max x y) := by
  have hsp : 0≤(S:ℝ) := by norm_num [S]
  unfold Inside maximum
  push_cast
  rw [mul_max_of_nonneg _ _ hsp]
  exact ⟨max_le_max ha.1 hb.1,max_le_max ha.2 hb.2⟩

theorem min_mem (ha : Inside A x) (hb : Inside B y) : Inside (minimum A B) (min x y) := by
  have hsp : 0≤(S:ℝ) := by norm_num [S]
  unfold Inside minimum
  push_cast
  rw [mul_min_of_nonneg _ _ hsp]
  exact ⟨min_le_min ha.1 hb.1,min_le_min ha.2 hb.2⟩

theorem abs_mem (h : Inside A x) : Inside (abs A) |x| := by
  unfold Inside abs
  push_cast
  have hs : 0≤(S:ℝ) := by norm_num [S]
  rw [← abs_of_nonneg hs,← abs_mul]
  constructor
  · apply max_le (abs_nonneg _) (max_le _ _)
    · exact (neg_le_neg h.2).trans (neg_le_abs _)
    · exact h.1.trans (le_abs_self _)
  · exact abs_le.mpr ⟨by linarith only [h.1,le_max_left (-(A.lo:ℝ)) (A.hi:ℝ)],
      h.2.trans (le_max_right _ _)⟩

theorem square_mem (h : Inside A x) : Inside (sqr A) (x^2) := by
  have h' := abs_mem h
  have hl : 0≤((abs A).lo:ℝ) := by unfold abs; push_cast; exact le_max_left _ _
  have hv := pow_le_pow_left₀ hl h'.1 2
  have hw := pow_le_pow_left₀ (hl.trans h'.1) h'.2 2
  have hs : 0<(S:ℝ) := by norm_num [S]
  have l : ((sqr A).lo:ℝ)*S ≤ ((abs A).lo:ℝ)^2 := by dsimp only [sqr]; exact_mod_cast down_le (show S≠0 by decide) ((abs A).lo^(2:ℕ))
  have u : ((abs A).hi:ℝ)^2 ≤ ((sqr A).hi:ℝ)*S := by dsimp only [sqr]; exact_mod_cast le_up (show S≠0 by decide) ((abs A).hi^(2:ℕ))
  rw [mul_pow,sq_abs] at hv hw
  constructor
  · exact le_of_mul_le_mul_right (by nlinarith only [l,hv]) hs
  · exact le_of_mul_le_mul_right (by nlinarith only [u,hw]) hs

theorem half_mem (h : Inside A x) : Inside (halve A) (x/2) := by
  have l : ((halve A).lo:ℝ)*2≤(A.lo:ℝ) := by exact_mod_cast down_le (by decide : (2:ℤ)≠0) A.lo
  have u : (A.hi:ℝ)≤((halve A).hi:ℝ)*2 := by exact_mod_cast le_up (by decide : (2:ℤ)≠0) A.hi
  constructor <;> linarith only [l,u,h.1,h.2]

end Bohr135.Axis.Fixed
