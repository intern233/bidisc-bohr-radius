import AngularSeries
import ModelPolynomial
import CurvatureCap
import PureWeak
import Mathlib.Tactic.FinCases

namespace BidiscBohr.Original
def WeakCurvature (r : ℝ) : Prop :=
  (∀ x ∈ coreAngles, DifferentiableAt ℝ (phi r) x) ∧
  ∀ x ∈ interior coreAngles, deriv (deriv (phi r)) x < -(1/10 : ℝ)

private theorem weak_tangent_bound {g : ℝ → ℝ} {D : Set ℝ} (hg : ConcaveOn ℝ D g)
    {x y d : ℝ} (hx : x ∈ D) (hy : y ∈ D) (hd : HasDerivAt g d x) :
    g y ≤ g x + d*(y-x) := by
  rcases lt_trichotomy x y with h | rfl | h
  · have hs := hg.slope_le_of_hasDerivAt hx hy h hd
    have hp := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h.le)
    have he : (y-x)*slope g x y = g y-g x := sub_smul_slope g x y
    nlinarith only [hp,he]
  · simp
  · have hs := hg.le_slope_of_hasDerivAt hy hx h hd
    have hp := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h.le)
    have he : (x-y)*slope g y x = g x-g y := sub_smul_slope g y x
    nlinarith only [hp,he]

theorem weak_tangent {r x y : ℝ} (hc : WeakCurvature r)
    (hx : x ∈ coreAngles) (hy : y ∈ coreAngles) :
    phi r y ≤ phi r x + (deriv (phi r) x)^2/(1/5 : ℝ) := by
  let f := phi r
  let g (t : ℝ) := f t + (1/20:ℝ)*t^2
  let d (t : ℝ) := deriv f t + (1/10:ℝ)*t
  have hg (z : ℝ) (hz : z ∈ coreAngles) : HasDerivAt g (d z) z := by
    have h := ((hc.1 z hz).hasDerivAt).add ((hasDerivAt_pow 2 z).const_mul (1/20:ℝ))
    have he : (1/20:ℝ)*(((2:ℕ):ℝ)*z^((2:ℕ)-1)) = 1/10*z := by norm_num <;> ring
    rw [he] at h
    exact h
  have hconv : StrictConcaveOn ℝ coreAngles g := by
    apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _)
    · exact fun z hz => (hg z hz).continuousAt.continuousWithinAt
    intro z hz
    have h2 := hc.2 z hz
    have hd2 : DifferentiableAt ℝ (deriv f) z :=
      differentiableAt_of_deriv_ne_zero (ne_of_lt (lt_trans h2 (by norm_num)))
    have hv : HasDerivAt d (deriv (deriv f) z + (1/10:ℝ)) z := by
      have hh := hd2.hasDerivAt.add ((hasDerivAt_id z).const_mul (1/10:ℝ))
      convert hh using 1 <;> first | rfl | simp
    have he : deriv g =ᶠ[nhds z] d := by
      filter_upwards [isOpen_interior.mem_nhds hz] with t ht
      exact (hg t (interior_subset ht)).deriv
    have hq := (hv.congr_of_eventuallyEq he).deriv
    change deriv (deriv g) z < 0
    rw [hq]
    linarith
  have htan := weak_tangent_bound hconv.concaveOn hx hy (hg x hx)
  dsimp only [g,d,f] at htan
  nlinarith only [htan,sq_nonneg (deriv (phi r) x - (1/10:ℝ)*(y-x))]


theorem weak_concave {r : ℝ} (h : WeakCurvature r) : StrictConcaveOn ℝ coreAngles (phi r) := by
  apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _)
  · exact fun t ht => (h.1 t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (h.2 t ht).trans (by norm_num)

theorem weak_anchor_endpoint {x : ℝ} (hx : x ∈ coreAngles) (hc : WeakCurvature lo)
    (outside : ∀ y ∈ angles, y ∉ coreAngles → phi lo y < 1)
    (hval : phi lo x ≤ 1-6/(10:ℝ)^62)
    (hslope : |deriv (phi lo) x| ≤ 1/(10:ℝ)^31) : familyMaximum lo < 1 := by
  have hr : lo ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨endpoints_ordered.1,endpoints_ordered.2.1.trans endpoints_ordered.2.2⟩
  obtain ⟨θ,hθ,heq,_⟩ := family_attains family_uniform_envelope hr
  rw [←heq]
  by_cases hh : θ ∈ coreAngles
  · have ht := weak_tangent hc hx hh
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hslope 2
    rw [sq_abs] at hsq
    linarith only [ht,hval,hsq]
  · exact outside θ hθ hh

#print axioms weak_anchor_endpoint
end BidiscBohr.Original


namespace BidiscBohr.Curvature
open Original

private theorem bound_layer {r t : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) (hR : r≤303/1000)
    (ht : t ∈ domain) (n : ℕ) (hn : n≠0) :
    layer r symMagnitudeDD n t ≤ bound (303/1000) n := by
  obtain ⟨hs,hc⟩ := domain_trig ht
  rw [layer,if_neg hn]
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), (303/1000:ℝ)^n*(2*(40*(n:ℝ)^2+16*(n:ℝ))) := by
      apply Finset.sum_le_sum; intro j hj
      have he : j+(n-j)=n := by have := Finset.mem_range.mp hj; omega
      have h := (le_abs_self _).trans (symMagnitudeDD_bound_of_trig j (n-j) (by omega) t hs hc)
      rw [←Nat.cast_add,he] at h
      have hp : 0≤40*(n:ℝ)^2+16*(n:ℝ) := by positivity
      have h2 := mul_le_mul_of_nonneg_left (symMagnitude_le_two j (n-j) t) hp
      have hu : symMagnitudeDD j (n-j) t ≤ 2*(40*(n:ℝ)^2+16*(n:ℝ)) := by linarith only [h,h2]
      exact (mul_le_mul_of_nonneg_left hu (pow_nonneg hr.1.le n)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.1.le hR n) (by positivity))
    _ = _ := by simp [bound]; ring

theorem angular_tail_twelve {r t : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) (hR : r≤303/1000)
    (ht : t ∈ domain) : deriv (deriv (phi r)) t ≤
      (∑ n ∈ Finset.range 12, layer r symMagnitudeDD n t) + 4/25 := by
  have h := angular_second_tail hr hR ht
  have eq := Finset.sum_range_add (fun n => layer r symMagnitudeDD n t) 12 7
  have hc : (∑ k ∈ Finset.range 7, layer r symMagnitudeDD (12+k) t) ≤
      ∑ k ∈ Finset.range 7, bound (303/1000) (12+k) :=
    Finset.sum_le_sum (fun k _ => bound_layer hr hR ht _ (by omega))
  have num : (∑ k ∈ Finset.range 7, bound (303/1000) (12+k)) + 1/7500 ≤ 4/25 := by
    norm_num [Finset.sum_range_succ,bound]
  linarith only [h,eq,hc,num]

theorem weak_of_finite {r : ℝ} (hr : r ∈ Set.Icc lo hi)
    (test : ∀ t ∈ interior coreAngles,
      (∑ n ∈ Finset.range 12, layer r symMagnitudeDD n t) + 4/25 < -(1/10:ℝ)) :
    WeakCurvature r := by
  have hu : r ∈ Set.Ioo (0:ℝ) 1 := ⟨endpoints_ordered.1.trans_le hr.1,hr.2.trans_lt endpoints_ordered.2.2⟩
  refine ⟨fun t ht => (angular_derivatives hu (core_subset_domain ht)).1.differentiableAt, ?_⟩
  intro t ht
  exact (angular_tail_twelve hu (hr.2.trans (by norm_num [hi,lowerNumerator]))
    (core_subset_domain (interior_subset ht))).trans_lt (test t ht)

#print axioms weak_of_finite
end BidiscBohr.Curvature

namespace BidiscBohr.IntPoly
def PrefixRows (a : Tables) (cut : ℕ) : Prop :=
  ∀ n : Fin (cut+1), ∀ j : Fin (n.val+1), rowOK a n j
private theorem rows {a : Tables} {cut : ℕ} (h : PrefixRows a cut) (j k : ℕ) (hn : j+k≤cut) :
    rowOK a (j+k) j := h ⟨j+k,by omega⟩ ⟨j,by change j<j+k+1; omega⟩

theorem tableInv {a : Tables} {cut : ℕ} (h : PrefixRows a cut) (j k : ℕ) (hn : j+k≤cut) :
    readP a.invRows j k = invP j k := by
  have eqn (j k : ℕ) (hn : j+k≤cut) :
      readP a.invRows j k = recurrence a j k := by simpa using (rows h j k hn).1
  induction j generalizing k with
  | zero => rw [eqn 0 k hn,recurrence,invP,mono]
  | succ j ih =>
    induction k with
    | zero => rw [eqn (j+1) 0 hn,recurrence,invP,mono]
    | succ k hk =>
      rw [eqn (j+1) (k+1) hn,recurrence,invP]
      rw [ih (k+1) (by omega),hk (by omega),ih k (by omega)]

theorem truePolynomials {a : Tables} {cut : ℕ} (h : PrefixRows a cut) (j k : ℕ) (hn : j+k≤cut) :
    readP a.normRows j k = normPoly j k ∧
    readP a.numRows j k = curvaturePoly (normPoly j k) := by
  have lookup := rows h j k hn
  simp only [rowOK,Nat.add_sub_cancel_left] at lookup
  have h1 (m l : ℕ) (hb : m+l≤cut) :
      (if m=0 then [] else readP a.invRows (m-1) l) = sP m l := by
    cases m with
    | zero => rfl
    | succ m => simpa [sP] using tableInv h m l (by omega)
  have h2 : (if j=0 ∨ k=0 then [] else readP a.invRows (j-1) (k-1))=xP j k := by
    cases j <;> cases k <;> first | rfl | simpa [xP] using tableInv h _ _ (by omega)
  have e : readP a.normRows j k = normPoly j k := by
    rw [lookup.2.1,fromInv,h1 j k hn,h1 k j (by omega),h2]
    rfl
  exact ⟨e,by rw [lookup.2.2,e]; rfl⟩

end BidiscBohr.IntPoly

namespace BidiscBohr.IntPoly
open Original Curvature

def weakSeed (c : ℕ) : ℤ := 718+42*c
def weakEntry (a : Tables) (c n j : ℕ) : Prop :=
  capOK (box (weakSeed c) 42 1000 (readP a.normRows j (n-j)))
    (box (weakSeed c) 42 1000 (readP a.numRows j (n-j))) (readU a c n j)
def WeakEntries (a : Tables) : Prop :=
  ∀ c : Fin 3, ∀ n : Fin 12, ∀ j : Fin (n.val+1), weakEntry a c n j
def weakSum (a : Tables) (c : ℕ) : ℚ :=
  ∑ n ∈ Finset.range 12, if n=0 then 0 else ∑ j ∈ Finset.range (n+1), radialWeight n (readU a c n j)
def WeakSums (a : Tables) : Prop :=
  ∀ c : Fin 3, weakSum a c + 4/25 < -(1/10:ℚ)

private theorem cos_range {θ : ℝ} (ht : θ ∈ coreAngles) :
    718 ≤ 1000*Real.cos θ ∧ 1000*Real.cos θ ≤ 844 := by
  have h0 : 0≤θ := by linarith only [ht.1]
  have h2 := pow_le_pow_left₀ h0 ht.2 2
  have h3 := pow_le_pow_left₀ h0 ht.2 3
  have hs : 11/20 ≤ Real.sin θ := by linarith only [h3,ht.1,Real.sin_ge_sub_cube h0]
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤11/20) hs 2
  refine ⟨by linarith only [h2,Real.one_sub_sq_div_two_le_cos (x:=θ)], ?_⟩
  by_contra! H
  have hh' := pow_lt_pow_left₀ (by linarith only [H] : 844/1000 < Real.cos θ)
    (by norm_num : (0:ℝ)≤844/1000) (by decide : (2:ℕ)≠0)
  nlinarith only [hh,hh', Real.sin_sq_add_cos_sq θ]

private theorem cover (x : ℝ) (hlo : 718≤1000*x) (hhi : 1000*x≤844) :
    ∃ (c : Fin 3) (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 ∧ x=((weakSeed c:ℝ)+42*t)/1000 := by
  have cell (c : Fin 3) (l : (weakSeed c:ℝ) ≤ 1000*x) (u : 1000*x ≤ (weakSeed c:ℝ)+42) :
      ∃ (c : Fin 3) (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 ∧ x=((weakSeed c:ℝ)+42*t)/1000 := by
    refine ⟨c,(1000*x-(weakSeed c:ℝ))/42,⟨by linarith,by linarith⟩,by ring⟩
  by_cases b0 : 1000*x ≤ 760
  · exact cell 0 (by norm_num [weakSeed]; exact hlo) (by norm_num [weakSeed]; exact b0)
  by_cases b1 : 1000*x ≤ 802
  · exact cell 1 (by norm_num [weakSeed]; exact (lt_of_not_ge b0).le) (by norm_num [weakSeed]; exact b1)
  exact cell 2 (by norm_num [weakSeed]; exact (lt_of_not_ge b1).le) (by norm_num [weakSeed]; exact hhi)

theorem weak_from_tables {a : Tables} (hrw : PrefixRows a 11) (hens : WeakEntries a) (hsm : WeakSums a)
    {r : ℝ} (hr : r ∈ Set.Icc lo hi) : WeakCurvature r := by
  apply weak_of_finite hr
  intro θ hθ
  have hc := interior_subset hθ
  have hcos := cos_range hc
  obtain ⟨c,t,ht,hx⟩ := cover (Real.cos θ) hcos.1 hcos.2
  obtain ⟨sinlo,coslo⟩ := domain_trig (core_subset_domain hc)
  have rlo : (30282/100000:ℝ) ≤ r := (by norm_num [lo,lowerNumerator] : (30282/100000:ℝ)≤lo).trans hr.1
  have rhi : r ≤ 30283/100000 := hr.2.trans (by norm_num [hi,lowerNumerator])
  have rpos : 0≤r := (by norm_num : (0:ℝ)≤30282/100000).trans rlo
  have value (n j : ℕ) (hn : n ∈ Finset.range 12) (hj : j ∈ Finset.range (n+1)) (hz : n≠0) :
      r^n*symMagnitudeDD j (n-j) θ ≤ (radialWeight n (readU a c n j):ℝ) := by
    have he : j+(n-j)=n := by have := Finset.mem_range.mp hj; omega
    have hp := truePolynomials hrw j (n-j) (by have := Finset.mem_range.mp hn; omega)
    have hh := modelCap j (n-j) (by omega) (by linarith : Real.sin θ≠0) (by linarith : Real.cos θ≠0)
      (weakSeed c) 42 1000 (by norm_num) ht hx
      (F := readP a.normRows j (n-j)) (N := readP a.numRows j (n-j)) (u := readU a c n j)
      (by rw [hp.1]; exact norm_value j (n-j) θ)
      (by rw [hp.2]; exact curvature_value j (n-j) (by omega) (by linarith) (by linarith))
      (hens c ⟨n,Finset.mem_range.mp hn⟩ ⟨j,Finset.mem_range.mp hj⟩)
    apply (mul_le_mul_of_nonneg_left hh (pow_nonneg rpos n)).trans
    unfold radialWeight
    split_ifs with u
    · push_cast
      exact mul_le_mul_of_nonpos_right (pow_le_pow_left₀ (by norm_num) rlo n) (by exact_mod_cast u.le)
    · push_cast
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ rpos rhi n) (by exact_mod_cast (le_of_not_gt u))
  have hs : (∑ n ∈ Finset.range 12, layer r symMagnitudeDD n θ) ≤ (weakSum a c:ℝ) := by
    unfold weakSum
    push_cast
    apply Finset.sum_le_sum; intro n hn
    by_cases hz : n=0
    · subst n; simp [layer]
    · simp only [layer,hz,if_false,Rat.cast_sum]
      exact Finset.sum_le_sum fun j hj => value n j hn hj hz
  have hc' : (weakSum a c:ℝ)+4/25 < -(1/10:ℝ) := by
    have q : (weakSum a c + 4/25:ℚ) < -(1/10:ℚ) := hsm c
    have h : ((weakSum a c +4/25:ℚ):ℝ) < ((-(1/10):ℚ):ℝ) := by exact_mod_cast q
    push_cast at h
    exact h
  linarith only [hs,hc']

#print axioms weak_from_tables
end BidiscBohr.IntPoly


namespace BidiscBohr.IntPoly
abbrev Raw := BidiscBohr.PureCurve.Tables

def fromRaw (p : Raw) : Tables := ⟨p.invRows,p.normRows,p.numRows,p.upperRows⟩

private theorem same_plus (p q : P) : plus p q = PureCurve.plus p q := by
  induction p generalizing q with
  | nil => rfl
  | cons a p ih => cases q <;> simp [plus,PureCurve.plus,ih]

private theorem same_sc (a : ℤ) (p : P) : sc a p = PureCurve.sc a p := rfl
private theorem same_minus (p q : P) : minus p q = PureCurve.minus p q := by
  simp only [minus,PureCurve.minus,neg,PureCurve.neg,same_sc,same_plus]
private theorem same_times (p q : P) : times p q = PureCurve.times p q := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [times,PureCurve.times,same_sc,same_plus,ih]
private theorem same_der (p : P) : derivP p = PureCurve.derivP p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [derivP,PureCurve.derivP,same_plus,ih]
private theorem same_shift (a b q : ℤ) (p : P) : shift a b q p = PureCurve.shift a b q p := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    cases he : PureCurve.shift a b q p with
    | mk u v => simp [shift,PureCurve.shift,ih,he,same_sc,same_plus]
private theorem same_limits (p : P) : limits p = PureCurve.limits p := by
  induction p with
  | nil => rfl
  | cons a p ih => cases he : PureCurve.limits p <;> simp [limits,PureCurve.limits,ih,he]

theorem box_same (a b q : ℤ) (p : P) : box a b q p = PureCurve.box a b q p := by
  cases he : PureCurve.shift a b q p <;> simp [box,PureCurve.box,same_shift,same_limits,he]

private theorem same_read (tab : Array P) (j k : ℕ) : readP tab j k = PureCurve.readP tab j k := rfl
private theorem same_rec (p : Raw) (j k : ℕ) : recurrence (fromRaw p) j k=PureCurve.recurrence p j k := by
  cases j <;> cases k <;> simp only [recurrence,PureCurve.recurrence,fromRaw,same_read,same_plus,same_minus]
private theorem same_fromInv (p : Raw) (j k : ℕ) : fromInv (fromRaw p) j k=PureCurve.fromInv p j k := by
  simp only [fromInv,PureCurve.fromInv,fromRaw,same_read,same_plus,same_minus,same_sc,same_times]
private theorem same_fromF (p : P) : fromF p=PureCurve.fromF p := by
  simp only [fromF,PureCurve.fromF,same_plus,same_minus,same_sc,same_times,same_der]

theorem row_of_raw (p : Raw) (n j : ℕ) (h : PureCurve.rowOK p n j) : rowOK (fromRaw p) n j := by
  dsimp only [rowOK]
  simp only [same_rec,same_fromInv,same_fromF]
  simpa only [fromRaw,same_read,PureCurve.rowOK] using h

private theorem comparison (f v : ℤ × ℤ × ℤ) (u : ℤ) (hf : 0<f.2.2) (hv : 0<v.2.2)
    (h : PureCurve.cap f v u) : capOK f v ((u:ℚ)/1000000) := by
  have F : (0:ℚ)<f.2.2 := by exact_mod_cast hf
  have V : (0:ℚ)<v.2.2 := by exact_mod_cast hv
  unfold capOK qLower qUpper
  rcases h with ⟨hu,hc⟩ | ⟨hu,hn,hf',hnum⟩
  · left; refine ⟨div_nonneg (by exact_mod_cast hu) (by norm_num),?_⟩
    rcases hc with hc | ⟨hl,hn⟩
    · left; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hc) V.le
    · right; refine ⟨div_nonneg (by exact_mod_cast hl) F.le,?_⟩
      have hq : (v.2.1:ℚ)^2 * (f.2.2:ℚ)^3 * (1000000:ℚ)^2 ≤
          16*(u:ℚ)^2*(f.1:ℚ)^3*(v.2.2:ℚ)^2 := by exact_mod_cast hn
      field_simp
      linarith only [hq]
  · right; refine ⟨div_neg_of_neg_of_pos (by exact_mod_cast hu) (by norm_num),
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn) V.le,
      div_nonneg (by exact_mod_cast hf') F.le,?_⟩
    have hq : 16*(u:ℚ)^2*(f.2.1:ℚ)^3*(v.2.2:ℚ)^2 ≤
        (v.2.1:ℚ)^2*(f.2.2:ℚ)^3*(1000000:ℚ)^2 := by exact_mod_cast hnum
    field_simp
    linarith only [hq]

private theorem box_pos (a b q : ℤ) (hq : 0<q) (poly : P) : 0<(box a b q poly).2.2 :=
  (box_ok a b q hq poly (t:=0) ⟨le_rfl,zero_le_one⟩).1

private theorem weak_of_raw_generic (p : Raw) (c n j : ℕ)
    (h : PureCurve.cap
      (PureCurve.box (weakSeed c) 42 1000 (PureCurve.readP p.normRows j (n-j)))
      (PureCurve.box (weakSeed c) 42 1000 (PureCurve.readP p.numRows j (n-j))) (PureCurve.signed p c n j)) :
    weakEntry (fromRaw p) c n j := by
  let f := readP p.normRows j (n-j)
  let v := readP p.numRows j (n-j)
  change capOK (box (weakSeed c) 42 1000 f) (box (weakSeed c) 42 1000 v)
    ((PureCurve.signed p c n j:ℚ)/1000000)
  apply comparison _ _ _ (box_pos _ _ _ (by norm_num) f) (box_pos _ _ _ (by norm_num) v)
  dsimp only [f,v]
  rw [box_same,box_same,same_read,same_read]
  exact h

private theorem same_seed (c : ℕ) : weakSeed c = PureCurve.Weak.seed c := rfl

set_option maxRecDepth 2048 in
theorem weak_of_raw (c n j : ℕ) (h : PureCurve.Weak.checked c n j) :
    weakEntry (fromRaw PureCurve.Weak.tab) c n j := by
  apply weak_of_raw_generic PureCurve.Weak.tab c n j
  dsimp only [PureCurve.Weak.checked,PureCurve.Weak.signature] at h
  rw [same_seed]
  exact h

end BidiscBohr.IntPoly
