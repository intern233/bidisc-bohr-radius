import C59a

/-! Dyadic cover and scalar error arithmetic for the one-angle terminal check.
A fixed-point bound is an ordinary rational with denominator 2^90. -/
namespace Bohr135.Axis
structure Row where
  lo : ℕ
  hi : ℕ
  gap : ℕ
  angle : ℕ
  matrix : ℕ
  nonlinear : ℕ
  deriving DecidableEq, Repr

def scale : ℕ := 2^90
def toQ (n : ℕ) : ℚ := (n:ℚ)/scale
def twiceTail : ℕ := 3243930714276561364240416
def tMax : ℚ := 1/20000

def Good (r : Row) : Prop :=
  ((216/100):ℚ)*tMax ≤ toQ r.gap ∨
  (((16/1000):ℚ) ≤ toQ r.angle ∧
    tMax*(toQ r.matrix+toQ twiceTail+toQ r.nonlinear-(523/10000)
      + (435/100)^2*tMax/(4*toQ r.angle)) ≤ toQ r.gap)

instance (r : Row) : Decidable (Good r) := inferInstanceAs (Decidable (_ ∨ _))

def chain (start : ℕ) : List Row → ℕ → Bool
  | [], stop => start == stop
  | r::rs, stop => start==r.lo && r.lo<r.hi && chain r.hi rs stop

theorem cover {start stop : ℕ} (rs : List Row) (hc : chain start rs stop)
    (hn : start<stop) {x : ℝ} (hx : (start:ℝ)≤x) (hy : x≤(stop:ℝ)) :
    ∃ r∈rs, (r.lo:ℝ)≤x ∧ x≤(r.hi:ℝ) := by
  induction rs generalizing start with
  | nil => simp [chain] at hc; omega
  | cons r rs ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
    by_cases hl : x≤(r.hi:ℝ)
    · exact ⟨r,List.mem_cons_self,by simpa [← hc.1.1] using hx,hl⟩
    · have hh : r.hi < stop := by exact_mod_cast (lt_of_lt_of_le (lt_of_not_ge hl) hy)
      obtain ⟨s,hs,ha,hb⟩ := ih hc.2 hh (le_of_not_ge hl)
      exact ⟨s,List.mem_cons_of_mem r hs,ha,hb⟩

/-- The numerical test is sound once the interval applications prove their
four scalar endpoint enclosures for the point under consideration. -/
theorem good_sound {r : Row} (hr : Good r) {G g D E T : ℝ}
    (hG : (toQ r.gap : ℝ)≤G) (hg : (toQ r.angle : ℝ)≤g)
    (hD : D≤(toQ r.matrix : ℝ)) (hE : E≤(toQ r.nonlinear : ℝ))
    (hT : 2*T≤(toQ twiceTail : ℝ)) :
    (216/100)*(tMax:ℝ)≤G ∨ ((16/1000)≤g ∧
      (tMax:ℝ)*(D+2*T+E-(523/10000)+(435/100)^2*(tMax:ℝ)/(4*g))≤G) := by
  rcases hr with he|⟨hh,hh'⟩
  · left
    exact (show (216/100)*(tMax:ℝ)≤(toQ r.gap:ℝ) by
      have hc := (Rat.cast_le (K:=ℝ)).mpr he
      push_cast at hc
      exact hc).trans hG
  · right
    have hangle : ((16/1000):ℝ) ≤ (toQ r.angle:ℝ) := by
      have hc := (Rat.cast_le (K:=ℝ)).mpr hh
      push_cast at hc
      exact hc
    refine ⟨hangle.trans hg,?_⟩
    have hpos : 0 < (toQ r.angle:ℝ) := lt_of_lt_of_le (by norm_num) hangle
    have hroot : (tMax:ℝ)*( (toQ r.matrix:ℝ)+(toQ twiceTail:ℝ)+(toQ r.nonlinear:ℝ)-(523/10000)
      +(435/100)^2*(tMax:ℝ)/(4*(toQ r.angle:ℝ))) ≤ (toQ r.gap:ℝ) := by
      have hc := (Rat.cast_le (K:=ℝ)).mpr hh'
      push_cast at hc
      exact hc
    apply le_trans _ (hroot.trans hG)
    apply mul_le_mul_of_nonneg_left _ (by norm_num [tMax])
    have hquot : (435/100)^2*(tMax:ℝ)/(4*g) ≤ (435/100)^2*(tMax:ℝ)/(4*(toQ r.angle:ℝ)) := by
      apply div_le_div_of_nonneg_left (by norm_num [tMax]) (by positivity)
      linarith
    linarith

end Bohr135.Axis
