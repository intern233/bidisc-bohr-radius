import PolarBloch
import ReflectedComparison
noncomputable section
namespace Bohr135.Polar
open BidiscBohr Optim.BohrRadius Bidisc.Agler ComplexConjugate
open scoped InnerProductSpace
def leftRightState (v : Plane) : Plane := WithLp.toLp 2 (conj v.fst,-conj v.snd)
theorem leftRight_norms (v : Plane) :
    ‖(leftRightState v).fst‖=‖v.fst‖ ∧ ‖(leftRightState v).snd‖=‖v.snd‖ := by
  change ‖conj v.fst‖=_ ∧ ‖-conj v.snd‖=_
  simp

theorem leftRight_cross (v : Plane) : cross (leftRightState v).fst (leftRightState v).snd =
    -conj (cross v.fst v.snd) := by
  change 2*conj (conj v.fst)*(-conj v.snd)= -conj (2*conj v.fst*v.snd)
  simp only [map_mul,map_ofNat,Complex.conj_conj]; ring

theorem signed_observed_coeff (c s : ℝ) (hcs : c^2+s^2=1) (a b : ℂ)
    (hn : ‖a‖^2+‖b‖^2=1) (hy : (cross a b).im≤0) (j k : ℕ) :
    observedCoeff c s a b j k=polarModelCoeff c s (u c s a b) (q c s a b) j k := by
  have h := bloch_identity c s hcs a b hn
  have sqr : Real.sqrt (1-(u c s a b)^2-(q c s a b)^2)=-(cross a b).im := by
    rw [show 1-(u c s a b)^2-(q c s a b)^2=(cross a b).im^2 by linarith,Real.sqrt_sq_eq_abs,abs_of_nonpos hy]
  obtain ⟨az,aw,iz,iw⟩ := numerator_coordinates c s a b hn
  rw [polarModelCoeff_explicit,sqr]
  apply Complex.ext <;>
    simp only [observedCoeff,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,az,aw,iz,iw,
      zero_mul,mul_zero,add_zero,zero_add,sub_zero] <;> ring

private def lagW (c : ℝ) : ℕ → ℕ → ℝ
  | _,0 => 0
  | j,k+1 => reciprocalCoeff c j k
private theorem lagW_swap (c : ℝ) (j k : ℕ) : firstShift c k j=lagW c j k := by
  cases k <;> simp [firstShift,lagW,reciprocalCoeff_swap]
private theorem lag_axis (c : ℝ) (j : ℕ) : reciprocalCoeff c j 0 = c^j := by cases j <;> rw [reciprocalCoeff]
private theorem general_rational_lags (c : ℝ) (A B : ℂ) (j k : ℕ) :
    ratCoeff 0 A B (-1) (-(c:ℂ)) (-(c:ℂ)) 1 j k =
      A*(firstShift c j k:ℂ)+B*(lagW c j k:ℂ)-(doubleShift c j k:ℂ) := by
  induction j,k using ratCoeff.induct with
  | case1 => simp [ratCoeff,firstShift,lagW,doubleShift]
  | case2 j ih =>
    rw [ratCoeff.eq_2,ih];cases j <;> simp [firstShift,lagW,doubleShift,lag_axis,pow_succ] <;> ring
  | case3 k ih =>
    rw [ratCoeff.eq_3,ih];cases k <;> simp [firstShift,lagW,doubleShift,reciprocalCoeff,pow_succ] <;> ring
  | case4 j k h1 h2 h3 =>
    rw [ratCoeff.eq_4,h1,h2,h3];cases j <;> cases k <;>
      simp [firstShift,lagW,doubleShift,lag_axis,reciprocalCoeff,pow_succ] <;> ring

def leftU (c s : ℝ) (v : Plane) : ℝ := u c s (leftRightState v).fst (leftRightState v).snd
def leftQ (c s : ℝ) (v : Plane) : ℝ := q c s (leftRightState v).fst (leftRightState v).snd
def leftRational (c s : ℝ) (v : Plane) (p : ℂ × ℂ) :=
  let g := leftRightState v
  ratNum 0 (numZ c s g.fst g.snd) (numW c s g.fst g.snd) (-1) p.1 p.2 /
    ratDen (-(c:ℂ)) (-(c:ℂ)) 1 p.1 p.2

/-- The actual signed complex coefficients, without absolute values. -/
theorem signed_rational_germ (c s : ℝ) (hcs : c^2+s^2=1) (v : Plane) (hv : ‖v‖=1)
    (hy : stateY v≤0) : HasBidiscCoefficients (leftRational c s v)
      (polarModelCoeff c s (leftU c s v) (leftQ c s v)) := by
  let g := leftRightState v
  have gn : ‖g.fst‖^2+‖g.snd‖^2=1 := by
    rw [(leftRight_norms v).1,(leftRight_norms v).2,← WithLp.prod_norm_sq_eq_of_L2,hv];norm_num
  have gy : (cross g.fst g.snd).im≤0 := by
    rw [leftRight_cross,Complex.neg_im,Complex.conj_im,neg_neg];exact hy
  have e := hasBidiscCoefficients_rat 0 (numZ c s g.fst g.snd) (numW c s g.fst g.snd) (-1) (-(c:ℂ)) (-(c:ℂ)) 1
  convert! e using 1
  funext j k
  rw [general_rational_lags,← lagW_swap]
  exact (signed_observed_coeff c s hcs g.fst g.snd gn gy j k).symm

end Bohr135.Polar
#print axioms Bohr135.Polar.signed_rational_germ
