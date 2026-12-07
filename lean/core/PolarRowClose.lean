import PolarComparisonEnd
import AxisData

open Matrix Finset Optim.BohrRadius Bohr135.Polar
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace BidiscBohr.SupportLayers
open Bohr135.Axis (Row Good toQ twiceTail tMax)
noncomputable section

/-- Complete the square at the actual t, retaining the sign of the
resulting linear term for all smaller nonnegative t. -/
theorem complete_square_comparison {actual best G g x k t T L : ℝ}
    (hpos : 0<g) (hG : 0≤G) (ht : 0≤t) (hT : t≤T)
    (hlocal : actual-best ≤ -G-g*x^2+t*(L+k*x))
    (hcell : T*(L+k^2*T/(4*g))≤G) : actual ≤ best := by
  have hs : k*t*x-g*x^2 ≤ k^2*t^2/(4*g) := (le_div_iff₀ (by positivity)).2
    (by nlinarith only [sq_nonneg (2*g*x-k*t)])
  have hterm : k^2*t^2/(4*g) ≤ t*(k^2*T/(4*g)) := by
    rw [show k^2*t^2/(4*g)=t*(k^2*t/(4*g)) by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hT (sq_nonneg _)) (by positivity)) ht
  have hb : t*(L+k^2*T/(4*g)) ≤ G := by
    by_cases h : 0≤L+k^2*T/(4*g)
    · exact (mul_le_mul_of_nonneg_right hT h).trans hcell
    · exact (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_ge h)).trans hG
  linarith only [hs,hterm,hb,hlocal]

/-- Consequences required of each hard leaf's actual centered data. All the
computation enters through a lower modulus per degree, the nonlinear bound
and a bound on the centered signed functional for the same F. -/
def HardLeaf (row : Row) (r θ : ℝ) (a₀ aRef : ℕ → ℕ → ℂ) (t : ℝ) : Prop :=
  ∃ m : ℕ → ℝ,
    (∀ d, 1≤d → d≤10 → 0≤m d) ∧
    (∀ d, 1≤d → d≤10 → ∀ p ∈ antidiagonal d,
      m d ≤ ‖polarModelCoeff (Real.cos θ) (Real.sin θ) 0 0 p.1 p.2‖) ∧
    nonlinearBudget (1/20000) r m 10 ≤ (toQ row.nonlinear:ℝ) ∧
    |truncSupport a₀ (polarPhase r (Real.cos θ) (Real.sin θ) 0 0) 10 -
      truncSupport aRef (SC.rawPhase r) 10| ≤ t*(toQ row.matrix:ℝ)

/-- Apply the kernel-checked disjunction in an actual row. Coarse rows
use the global transfer bound, and hard rows invoke the signed comparison
only within the remaining cap. -/
theorem polar_row_closure (row : Row) (hrow : row∈Bohr135.Axis.rows)
    (U : Mat) (hU : ‖U‖≤1) (v : State) (hv : ‖v‖=1)
    {F : ℂ × ℂ → Mat} (hF : AnalyticOn ℂ F unitBidisc)
    (hp : ∀ p ∈ unitBidisc,(F p+star (F p)).PosSemidef) (hc : (F (0,0)).PosSemidef)
    {a a₀ aRef : ℕ → ℕ → ℂ} (ha : HasBidiscCoefficients (bidiscProduct U v F) a)
    (ha₀ : HasBidiscCoefficients (bidiscProduct U SC.referenceState F) a₀)
    (hRef : HasBidiscCoefficients (bidiscProduct SC.referenceU SC.referenceState F) aRef)
    {r : ℝ} (hrng : 30282450/100000000 ≤ r ∧ r ≤ 30282530/100000000)
    (θ u q : ℝ) (hs : 0≤Real.sin θ) (hd : u^2+q^2≤1)
    (hY : (cross (v 0) (v 1)).im≤0)
    (hrot : u^2+q^2=(tau (v 0) (v 1))^2+(cross (v 0) (v 1)).re^2)
    (ht₀ : 2*(F (0,0)).trace.re≤1/20000)
    {best : ℝ} (hG : (toQ row.gap:ℝ)≤best-(∑' d,Bohr135.Axis.energyTerm r θ d))
    (hAng : 0<row.angle → (toQ row.angle:ℝ)≤r^2*Real.sin θ*(Real.cos θ)^2/2)
    (hHard : 0<row.angle → HardLeaf row r θ a₀ aRef (2*(F (0,0)).trace.re)) :
    let actual := fun j k => polarModelCoeff (Real.cos θ) (Real.sin θ) u q j k-a j k
    Summable (weightedMass actual r) ∧ (∑' d,weightedMass actual r d)+(2*(F (0,0)).trace.re)/1000≤best := by
  let c := Real.cos θ
  let s := Real.sin θ
  let x := Real.sqrt (u^2+q^2)
  let g := r^2*s*c^2/2
  let t := 2*(F (0,0)).trace.re
  let G := (toQ row.gap:ℝ)
  let A := fun j k => polarModelCoeff c s u q j k-a j k
  let value := ∑' d,weightedMass A r d
  have hgood : Good row := of_decide_eq_true ((List.all_eq_true.mp Bohr135.Axis.checked) row hrow)
  have hr : 0≤r := by linarith only [hrng.1]
  have hR : r ≤ (Support.R:ℝ) := by simpa only [Support.R,Rat.cast_div,Rat.cast_ofNat] using hrng.2
  have hpos : 0≤t := mul_nonneg (by norm_num) ((norm_nonneg _).trans (psd_norm_le_trace hc))
  have ht : t≤(tMax:ℝ) := by simpa only [tMax,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using ht₀
  have hGpos : 0≤G := by unfold G toQ; positivity
  have x2 : x^2=u^2+q^2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hxn : 0≤x := Real.sqrt_nonneg _
  have hg : 0≤g := by dsimp only [g]; positivity
  obtain ⟨hsm,hcoarse⟩ := polar_gross_comparison U hU v hv.le hF hp hc ha hr hR θ u q hs hd hG
  change value-best ≤ -G-g*(u^2+q^2)+(2149/1000)*t at hcoarse
  rw [←x2] at hcoarse
  refine ⟨hsm,?_⟩
  change value+t/1000 ≤ best
  by_cases he : (216/100)*(tMax:ℝ)≤G
  · linarith only [he,mul_nonneg hg (sq_nonneg x),ht,hcoarse,hpos]
  have hnot : ¬((216/100):ℚ)*tMax ≤ toQ row.gap := by
    intro h
    apply he
    change (216/100:ℝ)*(tMax:ℝ) ≤ (toQ row.gap:ℝ)
    have hh := (Rat.cast_le (K:=ℝ)).mpr h
    push_cast at hh
    exact hh
  have hbound := hgood.resolve_left hnot
  have hh : 0<row.angle := by
    by_contra! hn
    have hzero : row.angle=0 := by omega
    have h16 := hbound.1
    norm_num [hzero,toQ] at h16
  let D := (toQ row.matrix:ℝ)
  let B := (toQ row.nonlinear:ℝ)
  let twice := (toQ twiceTail:ℝ)
  have hnum := (Bohr135.Axis.good_sound hgood (G:=G) (g:=g) (D:=D) (E:=B)
    (T:=twice/2) le_rfl (hAng hh) le_rfl le_rfl (by linarith)).resolve_left he
  have hgl : 16/1000≤g := hnum.1
  by_cases hx : x≤83/1000
  · obtain ⟨m,hm,hm₀,hB,hD⟩ := hHard hh
    have hlocal := (polar_full_comparison U hU v hv hF hp hc ha ha₀ hRef hrng θ u q x hs hxn x2 hx hY hrot
      m hm hm₀ ht₀ hG hD).2
    change value+t/1000-best ≤ -G-g*x^2+t*(D+nonlinearBudget (1/20000) r m 10+twice-523/10000+(435/100)*x) at hlocal
    have hbox := hnum.2
    apply complete_square_comparison (g:=g) (x:=x) (k:=435/100) (t:=t) (T:=(tMax:ℝ)) (L:=D+B+twice-523/10000)
      (by linarith) hGpos hpos ht
    · refine hlocal.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hpos) _)
      change nonlinearBudget (1/20000) r m 10 ≤ B at hB
      linarith only [hB]
    · linarith only [hbox]
  · have hl : (83/1000:ℝ)^2 ≤ x^2 := pow_le_pow_left₀ (by norm_num) (le_of_not_ge hx) 2
    have hGX := mul_le_mul hgl hl (by norm_num) hg
    have htp : t≤1/20000 := ht₀
    linarith only [hGX,hcoarse,hGpos,htp]

theorem rectangle_le_mass (a : ℕ → ℕ → ℂ) {r : ℝ} (hr : 0≤r)
    (hs : Summable (weightedMass a r)) (N : ℕ) :
    finiteMajorant a r N ≤ ∑' d,weightedMass a r d := by
  let box := (range (N+1)) ×ˢ (range (N+1))
  let grade (p : ℕ × ℕ) := p.1+p.2
  let term (p : ℕ × ℕ) := ‖a p.1 p.2‖*r^(grade p)
  have inside : ∀ p∈box, grade p∈range (2*N+1) := by
    intro p hp
    obtain ⟨hj,hk⟩ := mem_product.mp hp
    have h := mem_range.mp hj
    have k := mem_range.mp hk
    apply mem_range.mpr
    dsimp [grade]
    omega
  have eqb : finiteMajorant a r N = ∑ p∈box,term p := by
    rw [show box=(range (N+1)) ×ˢ (range (N+1)) by rfl,sum_product];rfl
  rw [eqb,←sum_fiberwise_of_maps_to inside term]
  apply le_trans _ (hs.sum_le_tsum (range (2*N+1))
    (fun n _ => mul_nonneg (sum_nonneg fun p _ => norm_nonneg _) (pow_nonneg hr _)))
  apply sum_le_sum
  intro d _
  rw [sum_mul]
  calc
    _ ≤ ∑ p∈antidiagonal d,term p := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun p hp => mem_antidiagonal.mpr (mem_filter.mp hp).2
      · exact fun p _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr _)
    _ = _ := sum_congr rfl fun p hp => by simp only [term,grade,mem_antidiagonal.mp hp]

theorem normalized_rectangle_le (aH a : ℕ → ℕ → ℂ) {r : ℝ} (hr : 0≤r)
    (hs : Summable (weightedMass a r)) (h : ∀ j k, 0<j+k → ‖aH j k‖≤2*‖a j k‖) (N : ℕ) :
    finiteMajorant (PositiveReal.withoutConstant aH) r N ≤ 2*(∑' d,weightedMass a r d) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rectangle_le_mass a hr hs N) (by norm_num : (0:ℝ)≤2))
  unfold finiteMajorant
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
  unfold PositiveReal.withoutConstant
  split_ifs with he
  · simp [norm_nonneg]
  · exact h j k (by omega)

#print axioms complete_square_comparison
#print axioms polar_row_closure
#print axioms normalized_rectangle_le
end
end BidiscBohr.SupportLayers
