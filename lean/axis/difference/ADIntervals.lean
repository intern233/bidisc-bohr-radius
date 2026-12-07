import ADWitness
import AxisReference
import AxisGap
import AxisCenteredColumns
namespace Bohr135.Axis.Difference
open Raw.Difference
open scoped ComplexConjugate
noncomputable section

def castI (u : Raw.I) : Fixed := ⟨u.lo,u.hi⟩
def holds (u : Raw.I) (x : ℝ) := (castI u).Inside x
def fits (u : Z) (x : ℂ) := holds u.1 x.re ∧ holds u.2 x.im
def toRaw (r : Row) : Raw.Row := ⟨r.lo,r.hi⟩

theorem plusH {u v : Raw.I} {x y : ℝ} (h : holds u x) (g : holds v y) : holds (u.plus v) (x+y) :=
  Fixed.plus_mem h g
theorem minusH {u v : Raw.I} {x y : ℝ} (h : holds u x) (g : holds v y) : holds (u.minus v) (x-y) :=
  Fixed.minus_mem h g
theorem timesH {u v : Raw.I} {x y : ℝ} (h : holds u x) (g : holds v y) : holds (u.times v) (x*y) :=
  by
    unfold holds
    rw [show castI (u.times v)=(castI u).times (castI v) from rfl]
    exact Fixed.times_mem h g
theorem sqH {u : Raw.I} {x : ℝ} (h : holds u x) : holds u.sqr (x^2) := by
  unfold holds
  rw [show castI u.sqr=(castI u).sqr from rfl]
  exact Fixed.square_mem h
theorem ptH (n : ℤ) : holds (Raw.I.point n) n := Fixed.point_mem n
theorem negH {u : Raw.I} {x : ℝ} (h : holds u x) : holds u.neg (-x) := Fixed.neg_mem h
theorem intersectsH {u v : Raw.I} {x : ℝ} (h : holds u x) (g : holds v x) : holds (u.intersection v) x := Fixed.intersection_mem h g
theorem rootH {u : Raw.I} {x : ℝ} (h0 : 0≤u.lo) (h : holds u x) (hx : 0≤x) : holds (root u) (Real.sqrt x) := by
  have hh : 0≤u.hi := by
    have s : (0:ℝ)≤Fixed.S := by norm_num [Fixed.S]
    exact_mod_cast (mul_nonneg s hx).trans h.2
  exact Fixed.sqrt_sound hx (Fixed.root_ok (castI u) h0 hh) h
theorem invH {u : Raw.I} {x : ℝ} (hu : 0<u.lo) (h : holds u x) : holds u.inv x⁻¹ := by
  have hh : u.lo≤u.hi := by exact_mod_cast h.1.trans h.2
  exact Fixed.recip_sound (Fixed.inv_ok (castI u) hu hh) h
theorem magH {u : Z} {x : ℂ} (h : fits u x) : holds (mag u) ‖x‖ := by
  have sqlo (v : Raw.I) : 0≤v.sqr.lo := Int.ediv_nonneg (sq_nonneg _) (by decide)
  have g := rootH (add_nonneg (sqlo u.1) (sqlo u.2)) (plusH (sqH h.1) (sqH h.2))
    (add_nonneg (sq_nonneg _) (sq_nonneg _))
  simpa only [mag,Complex.norm_def,Complex.normSq_apply,← sq] using g

theorem mag_nonneg (u : Z) : 0≤(mag u).lo := Int.natCast_nonneg _
theorem zeroF : fits zero 0 := by constructor <;> simpa [zero,Raw.constZero] using ptH 0
theorem plusF {a b : Z} {x y : ℂ} (h : fits a x) (g : fits b y) : fits (plus a b) (x+y) :=
 ⟨plusH h.1 g.1,plusH h.2 g.2⟩
theorem timesF {a b : Z} {x y : ℂ} (h : fits a x) (g : fits b y) : fits (times a b) (x*y) := by
 constructor
 · exact minusH (timesH h.1 g.1) (timesH h.2 g.2)
 · exact plusH (timesH h.1 g.2) (timesH h.2 g.1)
theorem smulF {a : Raw.I} {b : Z} {x : ℝ} {y : ℂ} (h : holds a x) (g : fits b y) :
    fits (smul a b) ((x:ℂ)*y) := by
  simpa only [fits,smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,add_zero,mul_comm x] using And.intro (timesH g.1 h) (timesH g.2 h)

theorem sumF {α : Type} (l : List α) (f : α → Z) (g : α → ℂ) (h : ∀ i∈l, fits (f i) (g i)) :
    fits (sumZ l f) (l.map g).sum := by
  induction l with
  | nil => exact zeroF
  | cons a l ih => exact plusF (h a (.head _)) (ih fun i hi => h i (.tail _ hi))
theorem sumH {α : Type} (l : List α) (f : α → Raw.I) (g : α → ℝ) (h : ∀ i∈l, holds (f i) (g i)) :
    holds (sumI l f) (l.map g).sum := by
  induction l with
  | nil => simpa [sumI,Raw.constZero] using ptH 0
  | cons a l ih => exact plusH (h a (.head _)) (ih fun i hi => h i (.tail _ hi))

theorem wholeH {x : ℝ} (h : |x|≤1) : holds Raw.whole x := by
  have s : (0:ℝ) ≤ Fixed.S := by norm_num [Fixed.S]
  obtain ⟨u,v⟩ := abs_le.mp h
  change ((-Fixed.S:ℤ):ℝ)≤(Fixed.S:ℝ)*x ∧ (Fixed.S:ℝ)*x≤(Fixed.S:ℝ)
  push_cast
  exact ⟨by simpa using mul_le_mul_of_nonneg_left u s,mul_le_of_le_one_right s v⟩

theorem rpH {r : ℝ} (h : (lowerRadius:ℝ)≤r ∧ r≤(upperRadius:ℝ)) (d : ℕ) : holds (rp d) (r^d) := by
  induction d with
  | zero => simpa [rp,Raw.constOne] using ptH 1
  | succ d ih => exact pow_succ r d ▸ timesH ih (Input.radius_sound h.1 h.2)

theorem hpartsF {r : Row} {G : Input.Grid} (hg : Input.Valid r G) {x : ℝ}
    (hx : (Input.parameter r).Inside x) (h0 : 0≤x) (j k : ℕ) (hd : j+k≤15) :
    fits (hparts (toRaw r) G j k) (BidiscBohr.Original.coeff (2*Real.arctan x) j k) := by
  have hr := Input.centered_components r G hg x hx h0 j k hd
  have hR : castI (hparts (toRaw r) G j k).1 = Input.familyReal r G j k := by
    by_cases hj : j=0 <;> by_cases hk : k=0 <;>
      simp [castI,hparts,toRaw,Input.familyReal,Raw.left,Raw.down,Raw.cross,Input.left,Input.down,Input.cross,hj,hk] <;> rfl
  have hI : castI (hparts (toRaw r) G j k).2 = Input.familyImag r G j k := by
    by_cases hj : j=0 <;> by_cases hk : k=0 <;>
      simp [castI,hparts,toRaw,Input.familyImag,Raw.left,Raw.down,Input.left,Input.down,hj,hk] <;> rfl
  simpa only [fits,holds,hR,hI] using hr

def ph (θ ρ : ℝ) (j k : ℕ) : ℂ :=
 ((ρ^(j+k):ℝ):ℂ)*conj (BidiscBohr.Original.coeff θ j k)/(‖BidiscBohr.Original.coeff θ j k‖:ℂ)

theorem phaseF {r : Row} {G : Input.Grid} (hg : Input.Valid r G) {x ρ : ℝ}
    (hx : (Input.parameter r).Inside x) (h0 : 0≤x) (hρ : (lowerRadius:ℝ)≤ρ ∧ ρ≤(upperRadius:ℝ))
    (j k : ℕ) (hd : j+k≤15) :
    fits (phase (toRaw r) G j k) (ph (2*Real.arctan x) ρ j k) := by
  let z := BidiscBohr.Original.coeff (2*Real.arctan x) j k
  let v := hparts (toRaw r) G j k
  let u := conj z / (‖z‖:ℂ)
  have hz : fits v z := hpartsF hg hx h0 _ _ hd
  have hu : ‖u‖≤1 := by
    by_cases zz : z=0
    · simp [u,zz]
    · simp [u,norm_div,norm_ne_zero_iff.mpr zz]
  have re := wholeH ((Complex.abs_re_le_norm u).trans hu)
  have im := wholeH ((Complex.abs_im_le_norm u).trans hu)
  have cm : fits (if (mag v).lo=0 then (Raw.whole,Raw.whole) else
      ((v.1.times (mag v).inv).intersection Raw.whole,(v.2.neg.times (mag v).inv).intersection Raw.whole)) u := by
    split <;> rename_i hn
    · exact ⟨re,im⟩
    · have hr := invH (lt_of_le_of_ne (mag_nonneg v) (Ne.symm hn)) (magH hz)
      have h1 : u.re=z.re*‖z‖⁻¹ := by
        exact (Complex.div_ofReal_re (conj z) ‖z‖).trans (by simp only [Complex.conj_re,div_eq_mul_inv])
      have h2 : u.im=(-z.im)*‖z‖⁻¹ := by
        exact (Complex.div_ofReal_im (conj z) ‖z‖).trans (by simp only [Complex.conj_im,div_eq_mul_inv])
      exact ⟨intersectsH (h1 ▸ timesH hz.1 hr) re,intersectsH (h2 ▸ timesH (negH hz.2) hr) im⟩
  have hh := smulF (rpH hρ (j+k)) cm
  change fits _ (((ρ^(j+k):ℝ):ℂ)*conj z/(‖z‖:ℂ))
  simpa only [phase,v,u,mul_div_assoc] using hh

end
end Bohr135.Axis.Difference
