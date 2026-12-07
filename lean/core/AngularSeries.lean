import MagnitudeDerivatives
import AnchorTail
import PeakTangent
import Mathlib.Analysis.Calculus.SmoothSeries

namespace BidiscBohr.Curvature
open Original

def domain : Set ℝ := Set.Ioo (3/5) (19/25)

theorem core_subset_domain : coreAngles ⊆ domain := by
  intro t ht
  exact ⟨by linarith only [ht.1],by linarith only [ht.2]⟩

theorem domain_subset_angles : domain ⊆ angles := by
  intro t ht
  exact ⟨by linarith only [ht.1],by linarith only [ht.2,Real.two_le_pi]⟩

theorem domain_trig {t : ℝ} (ht : t ∈ domain) : 1/2 ≤ Real.sin t ∧ 7/10 ≤ Real.cos t := by
  have h0 : 0≤t := by linarith only [ht.1]
  have h2 := pow_le_pow_left₀ h0 ht.2.le 2
  have h3 := pow_le_pow_left₀ h0 ht.2.le 3
  constructor
  · linarith only [h3,ht.1,Real.sin_ge_sub_cube h0]
  · linarith only [h2,Real.one_sub_sq_div_two_le_cos (x:=t)]

noncomputable def layer (r : ℝ) (f : ℕ → ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if n=0 then 0 else ∑ j ∈ Finset.range (n+1), r^n * f j (n-j) x

noncomputable def bound (r : ℝ) (n : ℕ) : ℝ :=
  ((n:ℝ)+1)*2*(40*(n:ℝ)^2 + 16*(n:ℝ))*r^n

private theorem bound_summable {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) : Summable (bound r) := by
  have h : ‖r‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_pos hr.1] using hr.2
  have p := fun k : ℕ => summable_pow_mul_geometric_of_norm_lt_one k h
  have s := (((p 3).mul_left 80).add ((p 2).mul_left 112)).add ((p 1).mul_left 32)
  apply s.congr
  intro n
  simp only [Pi.add_apply,bound]
  ring

private theorem actual_layer (r : ℝ) (θ : ℝ) (n : ℕ) :
    Anchor.layer r θ n = layer r symMagnitude n θ := by
  by_cases hn : n=0
  · subst n; simp [Anchor.layer,layer,weight]
  · simp only [Anchor.layer,layer,hn,if_false]
    apply Finset.sum_congr rfl
    intro j hj
    have he : j+(n-j)=n := by have := Finset.mem_range.mp hj; omega
    rw [symMagnitude_actual,weight,he]
    ring

private theorem layer_deriv {f g : ℕ → ℕ → ℝ → ℝ} (r : ℝ) (n : ℕ) {t : ℝ}
    (h : ∀ j k : ℕ, j+k ≠ 0 → HasDerivAt (f j k) (g j k t) t) :
    HasDerivAt (layer r f n) (layer r g n t) t := by
  change HasDerivAt (fun y => layer r f n y) _ t
  by_cases hn : n=0
  · subst n; simp only [layer,if_true]; exact hasDerivAt_const t (0:ℝ)
  · simp only [layer,hn,if_false]
    apply HasDerivAt.fun_sum
    intro j hj
    exact (h j (n-j) (by have := Finset.mem_range.mp hj; omega)).const_mul (r^n)

private theorem bound_layers {f : ℕ → ℕ → ℝ → ℝ} {r t : ℝ} (hr : 0≤r)
    (h : ∀ j k : ℕ, j+k ≠ 0 → |f j k t| ≤ 2*(40*((j:ℝ)+k)^2 + 16*((j:ℝ)+k))) (n : ℕ) :
    ‖layer r f n t‖ ≤ bound r n := by
  by_cases hn : n=0
  · subst n; simp [layer,bound]
  · rw [layer,if_neg hn,Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ Finset.range (n+1), r^n * (2*(40*(n:ℝ)^2+16*(n:ℝ))) := by
        apply Finset.sum_le_sum
        intro j hj
        have he : j+(n-j)=n := by have := Finset.mem_range.mp hj; omega
        have hf := h j (n-j) (by omega)
        rw [←Nat.cast_add,he] at hf
        rw [abs_mul,abs_of_nonneg (pow_nonneg hr n)]
        exact mul_le_mul_of_nonneg_left hf (pow_nonneg hr n)
      _ = _ := by simp [bound]; ring

/-- The uniform double-series differentiation from page 11. Both derivatives
are the classical two-sided real derivatives, including at each core endpoint. -/
theorem derivatives {v w : ℕ → ℕ → ℝ → ℝ} {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (d : ∀ j k, j+k ≠ 0 → ∀ t ∈ domain, HasDerivAt (symMagnitude j k) (v j k t) t)
    (dd : ∀ j k, j+k ≠ 0 → ∀ t ∈ domain, HasDerivAt (v j k) (w j k t) t)
    (bv : ∀ j k, j+k ≠ 0 → ∀ t ∈ domain, |v j k t| ≤ 2*(40*((j:ℝ)+k)^2+16*((j:ℝ)+k)))
    (bw : ∀ j k, j+k ≠ 0 → ∀ t ∈ domain, |w j k t| ≤ 2*(40*((j:ℝ)+k)^2+16*((j:ℝ)+k)))
    {t : ℝ} (ht : t ∈ domain) :
    HasDerivAt (phi r) (∑' n, layer r v n t) t ∧
    HasDerivAt (deriv (phi r)) (∑' n, layer r w n t) t ∧ Summable (fun n => layer r w n t) := by
  have h0 (x : ℝ) (hx : x ∈ domain) : HasSum (fun n => layer r symMagnitude n x) (phi r x) :=
    (Anchor.grouped hr (domain_subset_angles hx)).congr_fun (fun n => (actual_layer r x n).symm)
  have b1 (n : ℕ) (x : ℝ) (hx : x ∈ domain) : ‖layer r v n x‖ ≤ bound r n :=
    bound_layers hr.1.le (fun j k h => bv j k h x hx) n
  have b2 (n : ℕ) (x : ℝ) (hx : x ∈ domain) : ‖layer r w n x‖ ≤ bound r n :=
    bound_layers hr.1.le (fun j k h => bw j k h x hx) n
  have first (x : ℝ) (hx : x ∈ domain) : HasDerivAt (phi r) (∑' n, layer r v n x) x := by
    have h := hasDerivAt_tsum_of_isPreconnected (bound_summable hr) (t:=domain) isOpen_Ioo
      isPreconnected_Ioo (fun n y hy => layer_deriv r n (fun j k h => d j k h y hy))
      b1 hx (h0 x hx).summable hx
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (h0 y hy).tsum_eq.symm
  refine ⟨first t ht,?_,(bound_summable hr).of_norm_bounded (fun n => b2 n t ht)⟩
  have h := hasDerivAt_tsum_of_isPreconnected (bound_summable hr) (t:=domain) isOpen_Ioo
    isPreconnected_Ioo (fun n y hy => layer_deriv r n (fun j k h => dd j k h y hy))
    b2 ht ((bound_summable hr).of_norm_bounded (fun n => b1 n t ht)) ht
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
  exact (first y hy).deriv

private theorem secondEstimate (j k : ℕ) (hn : j+k≠0) {t : ℝ} (ht : t ∈ domain) :
    |symMagnitudeDD j k t| ≤ 2*(40*((j:ℝ)+k)^2+16*((j:ℝ)+k)) := by
  have h := domain_trig ht
  have hp : 0 ≤ 40*((j:ℝ)+k)^2+16*((j:ℝ)+k) := by positivity
  exact (symMagnitudeDD_bound_of_trig j k hn t h.1 h.2).trans
    ((mul_le_mul_of_nonneg_left (symMagnitude_le_two j k t) hp).trans_eq (mul_comm _ _))

theorem angular_derivatives {r t : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) (ht : t ∈ domain) :
    HasDerivAt (phi r) (∑' n, layer r symMagnitudeD n t) t ∧
    HasDerivAt (deriv (phi r)) (∑' n, layer r symMagnitudeDD n t) t ∧
    Summable (fun n => layer r symMagnitudeDD n t) := by
  apply derivatives hr _ _ _ (fun j k hn _ ht => secondEstimate j k hn ht) ht
  · intro j k hn t ht
    obtain ⟨hs,hc⟩ := domain_trig ht
    exact symMagnitude_derivative j k hn t (by linarith) (by linarith)
  · intro j k hn t ht
    obtain ⟨hs,hc⟩ := domain_trig ht
    exact symMagnitudeD_derivative j k hn t (by linarith) (by linarith)
  · intro j k hn t ht
    obtain ⟨hs,hc⟩ := domain_trig ht
    have h := symMagnitudeD_bound_of_trig j k hn t hs hc
    have h2 := mul_le_mul_of_nonneg_left (symMagnitude_le_two j k t)
      (by positivity : (0:ℝ)≤4*((j:ℝ)+k))
    nlinarith only [h,h2,sq_nonneg ((j:ℝ)+k),Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) k]

theorem angular_second_tail {r t : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) (hR : r≤303/1000)
    (ht : t ∈ domain) : deriv (deriv (phi r)) t ≤
      (∑ n ∈ Finset.range 19, layer r symMagnitudeDD n t) + 1/7500 := by
  obtain ⟨_,hder,hs⟩ := angular_derivatives hr ht
  let R : ℝ := 303/1000
  let c (n : ℕ) : ℝ := ((n:ℝ)+1)*2*(40*(n:ℝ)^2+16*(n:ℝ))
  have hp (i : ℕ) : 0 ≤ c i := by dsimp [c]; positivity
  have hb (i : ℕ) : layer r symMagnitudeDD i t ≤ c i * R^i := by
    have h := bound_layers hr.1.le (fun j k hn => secondEstimate j k hn ht) i
    exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr.1.le hR i) (hp i)))
  have hstep (j : ℕ) : c (j+20)*R ≤ (9/25:ℝ)*c (j+19) := by
    dsimp [c,R]; push_cast
    nlinarith only [Nat.cast_nonneg (α:=ℝ) j, sq_nonneg (j:ℝ),
      pow_nonneg (Nat.cast_nonneg (α:=ℝ) j) 3]
  have hgeom (j : ℕ) : c (j+19)*R^(j+19) ≤ c 19*R^19*(9/25:ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have e : j.succ+19=(j+19)+1 := by omega
      rw [e,pow_succ R,pow_succ (9/25:ℝ),←mul_assoc (c 19*R^19)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num : 0≤(9/25:ℝ)))
      have h := mul_le_mul_of_nonneg_right (hstep j) (pow_nonneg (by norm_num [R] : 0≤R) (j+19))
      change c (j+20) * (R^(j+19)*R) ≤ c (j+19)*R^(j+19)*(9/25)
      linarith only [h]
  have hgeo := (summable_geometric_of_lt_one (by norm_num : 0≤(9/25:ℝ)) (by norm_num)).mul_left (c 19*R^19)
  have hd := ((summable_nat_add_iff 19).mpr hs).tsum_le_tsum
    (fun j => (hb (j+19)).trans (hgeom j)) hgeo
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hd
  have hg : c 19*R^19*(1-(9/25:ℝ))⁻¹ ≤ 1/7500 := by norm_num [c,R]
  have he := hs.sum_add_tsum_nat_add 19
  rw [hder.deriv]
  linarith only [he,hd,hg]

/-- A finite degree-18 curvature check suffices for the true unduncated Phi. -/
theorem inner_of_finite {r : ℝ} (hr : r ∈ Set.Icc lo hi)
    (test : ∀ t ∈ interior coreAngles,
      (∑ n ∈ Finset.range 19, layer r symMagnitudeDD n t) + 1/7500 < -(19/50:ℝ)) :
    InnerCurvature r := by
  have hu : r ∈ Set.Ioo (0:ℝ) 1 := ⟨endpoints_ordered.1.trans_le hr.1,hr.2.trans_lt endpoints_ordered.2.2⟩
  refine ⟨fun t ht => (angular_derivatives hu (core_subset_domain ht)).1.differentiableAt, ?_⟩
  intro t ht
  exact (angular_second_tail hu (hr.2.trans (by norm_num [hi,lowerNumerator]))
    (core_subset_domain (interior_subset ht))).trans_lt (test t ht)

#print axioms angular_derivatives
#print axioms angular_second_tail
#print axioms inner_of_finite
end BidiscBohr.Curvature
