import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BidiscBohr.IntPoly
abbrev P := List ℤ

def ev (x : ℝ) : P → ℝ
  | [] => 0
  | a::p => (a:ℝ) + x*ev x p

def plus : P → P → P
  | [], q => q
  | p, [] => p
  | a::p,b::q => (a+b)::plus p q

def sc (a : ℤ) (p : P) : P := p.map (a*·)
def neg (p : P) := sc (-1) p
def minus (p q : P) := plus p (neg q)

def times : P → P → P
  | [],_ => []
  | a::p,q => plus (sc a q) (0::times p q)

def derivP : P → P
  | [] => []
  | _::p => plus p (0::derivP p)

theorem eplus (p q : P) (x : ℝ) : ev x (plus p q) = ev x p+ev x q := by
  induction p generalizing q with
  | nil => simp [plus,ev]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,ev]
    | cons b q => simp [plus,ev,ih]; ring

theorem esc (a : ℤ) (p : P) (x : ℝ) : ev x (sc a p) = (a:ℝ)*ev x p := by
  induction p with
  | nil => simp [sc,ev]
  | cons b p ih => change _+x*ev x (sc a p) = _*(_+x*ev x p); rw [ih]; push_cast; ring

theorem eminus (p q : P) (x : ℝ) : ev x (minus p q)=ev x p-ev x q := by
  simp [minus,neg,eplus,esc]; ring

theorem etimes (p q : P) (x : ℝ) : ev x (times p q)=ev x p*ev x q := by
  induction p with
  | nil => simp [times,ev]
  | cons a p ih => simp only [times,eplus,esc,ev,Int.cast_zero,zero_add,ih]; ring

theorem hasDerivAt_ev (p : P) (x : ℝ) : HasDerivAt (fun t => ev t p) (ev x (derivP p)) x := by
  induction p with
  | nil => simpa [ev,derivP] using hasDerivAt_const x (0:ℝ)
  | cons a p ih =>
    have h := ((hasDerivAt_id x).mul ih).const_add (a:ℝ)
    simpa [ev,derivP,eplus,add_comm] using h

/-- Homogeneous evaluation at (a+b t)/q; the first component is the positive
integer denominator. All interval checks only reduce exact integer operations. -/
def shift (a b q : ℤ) : P → ℤ × P
  | [] => (1,[])
  | c::p =>
    let (d,s) := shift a b q p
    (q*d,plus [c*q*d] (plus (sc a s) (0::sc b s)))

theorem shift_ok (a b q : ℤ) (hq : 0<q) (p : P) (t : ℝ) :
    0 < (shift a b q p).1 ∧
    ev t (shift a b q p).2 = ((shift a b q p).1:ℝ)*ev (((a:ℝ)+b*t)/q) p := by
  induction p with
  | nil => simp [shift,ev]
  | cons c p ih =>
    simp only [shift,eplus,ev,esc,Int.cast_zero,zero_add,mul_zero,add_zero,
      Int.cast_mul,ih.2]
    refine ⟨mul_pos hq ih.1, ?_⟩
    have hne : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
    field_simp [hne] <;> ring

def limits : P → ℤ × ℤ
  | [] => (0,0)
  | a::p =>
    let (l,h) := limits p
    (a + min 0 l, a + max 0 h)

theorem limits_ok (p : P) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((limits p).1:ℝ) ≤ ev t p ∧ ev t p ≤ ((limits p).2:ℝ) := by
  induction p with
  | nil => simp [limits,ev]
  | cons a p ih =>
    simp only [limits,ev,Int.cast_add,Int.cast_min,Int.cast_max,Int.cast_zero,
      add_le_add_iff_left]
    constructor
    · rcases le_total 0 (ev t p) with hp | hp
      · exact (min_le_left _ _).trans (mul_nonneg ht.1 hp)
      · exact (min_le_right _ _).trans (ih.1.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (neg_nonneg.mpr hp)]))
    · rcases le_total 0 (ev t p) with hp | hp
      · exact (le_trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) hp]) ih.2).trans (le_max_right _ _)
      · exact (mul_nonpos_of_nonneg_of_nonpos ht.1 hp).trans (le_max_left _ _)

def box (a b q : ℤ) (p : P) : ℤ × ℤ × ℤ :=
  let (d,s) := shift a b q p
  let (l,h) := limits s
  (l,h,d)

theorem box_ok (a b q : ℤ) (hq : 0<q) (p : P) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let B := box a b q p
    0 < B.2.2 ∧ (B.1:ℝ) ≤ B.2.2*ev (((a:ℝ)+b*t)/q) p ∧
    (B.2.2:ℝ)*ev (((a:ℝ)+b*t)/q) p ≤ B.2.1 := by
  dsimp only [box]
  obtain ⟨hd,he⟩ := shift_ok a b q hq p t
  have hl := limits_ok (shift a b q p).2 ht
  rw [he] at hl
  exact ⟨hd,hl⟩

end BidiscBohr.IntPoly
