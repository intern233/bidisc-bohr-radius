import AxisInput
import FixedDerived
import ReciprocalMinor

namespace Bohr135.Axis.Input
open Bohr135.Axis BidiscBohr
abbrev RealTable := ℕ → ℕ → ℝ

def rleft (F : RealTable) (j k : ℕ) := if j=0 then 0 else F (j-1) k
def rdown (F : RealTable) (j k : ℕ) := if k=0 then 0 else F j (k-1)
def rcross (F : RealTable) (j k : ℕ) := if j=0 ∨ k=0 then 0 else F (j-1) (k-1)

theorem reciprocal_step_all (c : ℝ) (j k : ℕ) (hn : j+k≠0) :
    reciprocalCoeff c j k =
      c*(rleft (reciprocalCoeff c) j k + rdown (reciprocalCoeff c) j k) -
        rcross (reciprocalCoeff c) j k := by
  have axis (n : ℕ) : reciprocalCoeff c n 0 = c^n := by cases n <;> simp [reciprocalCoeff]
  cases j <;> cases k <;> simp [reciprocalCoeff,rleft,rdown,rcross,pow_succ',axis] at * <;> omega

theorem widen {A B : Fixed} (h : enclosure A B) {x : ℝ} (hB : Fixed.Inside B x) :
    Fixed.Inside A x := by
  simp only [enclosure,Bool.and_eq_true,decide_eq_true_eq] at h
  have h₁ : (A.lo:ℝ)≤B.lo := by exact_mod_cast h.1
  have h₂ : (B.hi:ℝ)≤A.hi := by exact_mod_cast h.2
  exact ⟨h₁.trans hB.1,hB.2.trans h₂⟩

theorem step_contains (P : Table) (cI : Fixed) (c : ℝ) {j k : ℕ} (hn : j+k≠0)
    (hc : cI.Inside c) (hp : ∀ p q, p+q<j+k → (P p q).Inside (reciprocalCoeff c p q)) :
    (step cI P j k).Inside (reciprocalCoeff c j k) := by
  have hz := Fixed.point_mem (0:ℤ)
  have h1 : (left P j k).Inside (rleft (reciprocalCoeff c) j k) := by
    by_cases hj : j=0
    · simpa [left,rleft,constZero,hj] using hz
    · simpa [left,rleft,hj] using hp (j-1) k (by omega)
  have h2 : (down P j k).Inside (rdown (reciprocalCoeff c) j k) := by
    by_cases hk : k=0
    · simpa [down,rdown,constZero,hk] using hz
    · simpa [down,rdown,hk] using hp j (k-1) (by omega)
  have h3 : (cross P j k).Inside (rcross (reciprocalCoeff c) j k) := by
    by_cases h0 : j=0 ∨ k=0
    · simpa [cross,rcross,constZero,h0] using hz
    · simpa [cross,rcross,h0] using hp (j-1) (k-1) (by omega)
  rw [reciprocal_step_all c j k hn]
  exact Fixed.minus_mem (Fixed.times_mem hc (Fixed.plus_mem h1 h2)) h3

theorem valid_of_global (r : Row) (G : Grid) (h : Valid r G) {j k : ℕ} (hh : j+k≤15) :
    ValidAt r G j k := by
  have h' := List.all_eq_true.mp h (j+k) (by simp <;> omega)
  have hv := List.all_eq_true.mp h' j (by simp <;> omega)
  simpa using hv

/-- Every individual reciprocal bound in a certified table holds on the entire
cell, including the bounds clipped by a midpoint Lipschitz estimate. -/
theorem enclosed_inverse (r : Row) (G : Grid) (hdata : Valid r G) (c cm : ℝ)
    (hc : (cos r).Inside c) (hm : (midpointCos r).Inside cm)
    (hunit : ∀ j k, Fixed.Inside whole (reciprocalCoeff c j k))
    (hunitm : ∀ j k, Fixed.Inside whole (reciprocalCoeff cm j k))
    (hclip : ∀ j k, |(Fixed.S:ℝ)*(reciprocalCoeff c j k-reciprocalCoeff cm j k)|≤(wt r (j+k):ℝ))
    (j k : ℕ) (hn : j+k≤15) :
    (lookup G true j k).Inside (reciprocalCoeff cm j k) ∧
    (lookup G false j k).Inside (reciprocalCoeff c j k) := by
  generalize hh : j+k=n at hn
  induction n using Nat.strong_induction_on generalizing j k with
  | h n ih =>
    have h := valid_of_global r G hdata (by omega : j+k≤15)
    by_cases h₀ : j+k=0
    · have hj : j=0 := by omega
      have hk : k=0 := by omega
      subst j k
      simp [ValidAt] at h
      constructor
      · apply widen h.1
        simpa [constOne,reciprocalCoeff] using Fixed.point_mem 1
      · apply widen h.2
        simpa [constOne,reciprocalCoeff] using Fixed.point_mem 1
    · simp only [ValidAt,if_neg h₀,Bool.and_eq_true] at h
      have lower (p q : ℕ) (hpq : p+q<j+k) :=
        ih (p+q) (by omega) p q rfl (by omega)
      have hmid := widen h.1 (Fixed.intersection_mem
        (step_contains _ _ _ h₀ hm (fun p q hq => (lower p q hq).1)) (hunitm j k))
      refine ⟨hmid,widen h.2 (Fixed.intersection_mem
        (step_contains _ _ _ h₀ hc (fun p q hq => (lower p q hq).2))
        (Fixed.intersection_mem ?_ (hunit j k)))⟩
      obtain ⟨hlo,hhi⟩ := abs_le.mp (hclip j k)
      unfold expand Fixed.Inside
      push_cast
      constructor <;> linarith only [hlo,hhi,hmid.1,hmid.2]

end Bohr135.Axis.Input
