import IntegerPolynomial
import MagnitudeDerivatives

namespace BidiscBohr.IntPoly

def mono (n : ℕ) : P := List.replicate n 0 ++ [1]
theorem emono (n : ℕ) (x : ℝ) : ev x (mono n) = x^n := by
  induction n with
  | zero => simp [mono,ev]
  | succ n ih =>
    change (0:ℤ)+x*ev x (mono n) = _
    rw [ih,pow_succ]; norm_num; ring

def invP : ℕ → ℕ → P
  | 0,k => mono k
  | j+1,0 => mono (j+1)
  | j+1,k+1 => minus (0::plus (invP j (k+1)) (invP (j+1) k)) (invP j k)
termination_by j k => (j,k)

theorem einv (x : ℝ) (j k : ℕ) : ev x (invP j k)=reciprocalCoeff x j k := by
  induction j generalizing k with
  | zero => simp [invP,reciprocalCoeff,emono]
  | succ j ih =>
    induction k with
    | zero => simp [invP,reciprocalCoeff,emono]
    | succ k hk => rw [invP,reciprocalCoeff,eminus,ev,eplus,ih,hk,ih]; simp

def sP : ℕ → ℕ → P
  | 0,_ => []
  | j+1,k => invP j k

def xP : ℕ → ℕ → P
  | j+1,k+1 => invP j k
  | _,_ => []

theorem es (x : ℝ) (j k : ℕ) : ev x (sP j k)=firstShift x j k := by
  cases j <;> simp [sP,firstShift,einv,ev]
theorem ex (x : ℝ) (j k : ℕ) : ev x (xP j k)=doubleShift x j k := by
  cases j <;> cases k <;> simp [xP,doubleShift,einv,ev]

def X : P := [0,1]
def K : P := [1,0,-1]
def sqP (p : P) := times p p
def normPoly (j k : ℕ) : P :=
  let l := plus (sP j k) (sP k j)
  let u := minus (0::l) (sc 2 (xP j k))
  plus (sqP u) (times K (sqP l))

def curvaturePoly (f : P) : P :=
  let d := derivP f
  let a := minus (times K (derivP d)) (0::d)
  minus (sc 2 (times f a)) (times K (sqP d))

theorem norm_value (j k : ℕ) (t : ℝ) :
    ev (Real.cos t) (normPoly j k) = (symMagnitude j k t)^2 := by
  rw [symMagnitude_sq]
  simp only [symmetricReal,symmetricImag,polarModelCoeff_explicit,normPoly,sqP,
    etimes,eminus,esc,eplus,ev,K,es,ex]
  norm_num
  linear_combination -(firstShift (Real.cos t) j k + firstShift (Real.cos t) k j)^2 *
     (Real.sin_sq_add_cos_sq t)

private theorem first_id (j k : ℕ) (n : j+k≠0) {t : ℝ}
    (hs : Real.sin t ≠ 0) (hc : Real.cos t ≠ 0) :
    ev (Real.cos t) (derivP (normPoly j k))*(-Real.sin t) =
      2*symMagnitude j k t*symMagnitudeD j k t := by
  have left := (hasDerivAt_ev (normPoly j k) (Real.cos t)).comp t (Real.hasDerivAt_cos t)
  have right := (symMagnitude_derivative j k n t hs hc).pow 2
  have ee : (fun y => (symMagnitude j k y)^2) =ᶠ[nhds t] (fun y => ev (Real.cos y) (normPoly j k)) :=
    Filter.Eventually.of_forall fun z => (norm_value j k z).symm
  have h := (left.congr_of_eventuallyEq ee).unique right
  norm_num at h
  linarith only [h]

theorem curvature_value (j k : ℕ) (n : j+k ≠ 0) {t : ℝ}
    (hs : Real.sin t ≠ 0) (hc : Real.cos t ≠ 0) :
    ev (Real.cos t) (curvaturePoly (normPoly j k)) =
      4*(symMagnitude j k t)^3*symMagnitudeDD j k t := by
  let F := normPoly j k
  let c := Real.cos t
  let s := Real.sin t
  let m := symMagnitude j k t
  let m' := symMagnitudeD j k t
  let m'' := symMagnitudeDD j k t
  have left := ((hasDerivAt_ev (derivP F) c).comp t (Real.hasDerivAt_cos t)).mul
    (Real.hasDerivAt_sin t).neg
  have right := ((symMagnitude_derivative j k n t hs hc).const_mul 2).mul
    (symMagnitudeD_derivative j k n t hs hc)
  have hn : (fun u => 2*symMagnitude j k u*symMagnitudeD j k u) =ᶠ[nhds t]
      (fun u => ev (Real.cos u) (derivP F)*(-Real.sin u)) := by
    filter_upwards [Real.continuous_sin.continuousAt.eventually_ne hs,
      Real.continuous_cos.continuousAt.eventually_ne hc] with u hu hv
    exact (first_id j k n hu hv).symm
  have eq := (left.congr_of_eventuallyEq hn).unique right
  change (ev c (derivP (derivP F))*(-s))*(-s)+ev c (derivP F)*(-c) =
    (2*m')*m'+(2*m)*m'' at eq
  have e1 : ev c (derivP F)*(-s) = 2*m*m' := first_id j k n hs hc
  have e0 : ev c F = m^2 := norm_value j k t
  have circle : s^2+c^2=1 := Real.sin_sq_add_cos_sq t
  have evK : ev c K = s^2 := by simp [K,ev]; nlinarith only [circle]
  change ev c (curvaturePoly F) = 4*m^3*m''
  rw [curvaturePoly,eminus,esc,etimes,etimes,sqP,etimes,eminus,etimes,ev,evK,e0]
  norm_num
  linear_combination 2*m^2*eq - (ev c (derivP F)*(-s)+2*m*m')*e1

end BidiscBohr.IntPoly
