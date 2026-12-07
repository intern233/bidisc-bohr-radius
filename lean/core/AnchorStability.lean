import AnchorReplay
import OriginalTarget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BidiscBohr.Anchor

def left {α : Type*} [Zero α] (f : ℕ → ℕ → α) (j k : ℕ) : α :=
  if j=0 then 0 else f (j-1) k
def down {α : Type*} [Zero α] (f : ℕ → ℕ → α) (j k : ℕ) : α :=
  if k=0 then 0 else f j (k-1)
def diag {α : Type*} [Zero α] (f : ℕ → ℕ → α) (j k : ℕ) : α :=
  if j=0 ∨ k=0 then 0 else f (j-1) (k-1)

/-- Stability for the weighted two-dimensional coefficient recurrence. -/
theorem abs_error_le_three (err : ℕ → ℕ → ℝ) (N : ℕ) (a e d : ℝ)
    (ha : 0 ≤ a) (he : 0 ≤ e) (hd : 0 < d) (hc : 3*(2*a+e) ≤ 2*d)
    (h : ∀ j k, j+k ≤ N →
      |d*err j k-a*(left err j k+down err j k)+e*diag err j k| ≤ d)
    (j k : ℕ) (hn : j+k ≤ N) : |err j k| ≤ 3 := by
  suffices H : ∀ n ≤ N, ∀ j k, j+k=n → |err j k| ≤ 3 from H (j+k) hn j k rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn j k hjk
    have hi (u v : ℕ) (h0 : u+v<n) := ih (u+v) h0 (by omega) u v rfl
    have hL : |left err j k| ≤ 3 := by
      by_cases hz : j=0
      · simp [left,hz]
      · simpa [left,hz] using hi (j-1) k (by omega)
    have hD : |down err j k| ≤ 3 := by
      by_cases hz : k=0
      · simp [down,hz]
      · simpa [down,hz] using hi j (k-1) (by omega)
    have hG : |diag err j k| ≤ 3 := by
      by_cases hz : j=0 ∨ k=0
      · simp [diag,hz]
      · simpa [diag,hz] using hi (j-1) (k-1) (by omega)
    have hres := abs_le.mp (h j k (by omega))
    have hL' := abs_le.mp hL
    have hD' := abs_le.mp hD
    have hG' := abs_le.mp hG
    have hl := mul_le_mul_of_nonneg_left (add_le_add hL'.1 hD'.1) ha
    have hu := mul_le_mul_of_nonneg_left (add_le_add hL'.2 hD'.2) ha
    have gl := mul_le_mul_of_nonneg_left hG'.1 he
    have gu := mul_le_mul_of_nonneg_left hG'.2 he
    apply abs_le.mpr
    constructor
    · apply (mul_le_mul_iff_right₀ hd).mp
      linarith
    · apply (mul_le_mul_iff_right₀ hd).mp
      linarith

/-- A square-root-free enclosure gives the integer norm within seven scale units. -/
theorem norm_error_le_seven (z : ℂ) (x y m : ℝ) (hm : 0≤m)
    (hx : |z.re-x|≤3) (hy : |z.im-y|≤3)
    (hl : m^2≤x^2+y^2) (hu : x^2+y^2<(m+1)^2) : |‖z‖-m|≤7 := by
  let q : ℂ := ⟨x,y⟩
  have hq : ‖q‖^2=x^2+y^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    dsimp [q]
    ring
  have hlow : m≤‖q‖ := by nlinarith only [hl,hq,norm_nonneg q,hm]
  have hupp : ‖q‖≤m+1 := by nlinarith only [hu,hq,norm_nonneg q,hm]
  have hdiff : ‖z-q‖ ≤ 6 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    change |z.re-x|+|z.im-y| ≤ 6
    linarith
  have ht := abs_le.mp ((abs_norm_sub_norm_le z q).trans hdiff)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end BidiscBohr.Anchor
