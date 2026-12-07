import AxisBase
namespace Bohr135.Axis
open Finset

def upperRadius : ℚ := 30282530/100000000
private def rootUp (n : ℕ) : ℚ := (((n*10^20).sqrt+1:ℕ):ℚ)/10^10
private theorem roots : ∀ i : Fin 51, (i.val:ℚ)≤(rootUp i)^2 := by decide +kernel
private theorem sqrt_le {n : ℕ} (hn : n<51) : Real.sqrt n≤(rootUp n:ℝ) := by
  have h' := roots ⟨n,hn⟩
  apply (Real.sqrt_le_left (by unfold rootUp; positivity)).mpr
  exact_mod_cast h'

noncomputable def energy (r : ℝ) (n : ℕ) := r^n*(n:ℝ)^2*Real.sqrt (n+1)
private def finiteQ : ℚ := ∑ k ∈ range 39, upperRadius^(k+11)*((k+11:ℕ):ℚ)^2*rootUp (k+12)
private def geoQ : ℚ := 50^3*upperRadius^50
private theorem num : 2*(finiteQ+2*geoQ) ≤ toQ twiceTail := by decide +kernel

private theorem finite_bound {r : ℝ} (hr : 0≤r) (hR : r≤(upperRadius:ℝ)) :
    ∑ k ∈ range 39, energy r (k+11) ≤ (finiteQ:ℝ) := by
  have rpos : 0≤(upperRadius:ℝ) := by norm_num [upperRadius]
  unfold finiteQ
  rw [Rat.cast_sum]
  apply Finset.sum_le_sum
  intro k hk
  have hroot := sqrt_le (n:=k+12) (by have := mem_range.mp hk; omega)
  unfold energy
  simp only [Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast]
  have he : (((k+11:ℕ):ℝ)+1)=((k+12:ℕ):ℝ) := by push_cast; ring
  rw [he]
  gcongr <;> positivity

private theorem far {r : ℝ} (hr : 0≤r) (hR : r≤(upperRadius:ℝ)) (j : ℕ) :
    energy r (j+50) ≤ (geoQ:ℝ)*(1/2:ℝ)^j := by
  let x : ℝ := j+50
  let R : ℝ := upperRadius
  have rpos : 0≤R := by norm_num [R,upperRadius]
  have gpos : 0≤(geoQ:ℝ) := by norm_num [geoQ,upperRadius]
  have hx : 2≤x := by dsimp [x]; linarith only [(show 0≤(j:ℝ) by positivity)]
  have hx0 : 0≤x := by linarith
  have hxN : ((j+50:ℕ):ℝ)=x := by simp [x]
  have hs : Real.sqrt (x+1)≤x := by
    apply (Real.sqrt_le_left hx0).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) hx0]
  have hbern := one_add_mul_le_pow (R:=ℝ) (a:=1/50) (by norm_num) j
  have hlinear : x ≤ 50*(51/50:ℝ)^j := by
    dsimp [x]
    norm_num at hbern ⊢
    convert (show (j:ℝ)+50 ≤ 50*(1+1/50:ℝ)^j by linarith) using 1 <;> norm_num
  have hgeo : R*(51/50:ℝ)^3≤1/2 := by norm_num [R,upperRadius]
  have hp := pow_le_pow_left₀ (by positivity : 0≤R*(51/50:ℝ)^3) hgeo j
  unfold energy
  rw [hxN]
  calc
    _ ≤ R^(j+50)*x^2*x := by gcongr <;> positivity
    _ ≤ R^(j+50)*(50*(51/50:ℝ)^j)^3 := by
      rw [show R^(j+50)*x^2*x=R^(j+50)*x^3 by ring]
      gcongr <;> positivity
    _ = (geoQ:ℝ)*(R*(51/50:ℝ)^3)^j := by
      have hq : (geoQ:ℝ)=50^3*R^50 := by norm_num [geoQ,R]
      rw [hq,pow_add,mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm j 3]
      ring
    _ ≤ _ := by gcongr <;> positivity

/-- The twice-tail constant used by the one-angle certificate bounds the
actual entire infinite series for every supported radius. -/
theorem actual_twice_tail {r : ℝ} (hr : 0≤r) (hR : r≤(upperRadius:ℝ)) :
    Summable (fun k => energy r (k+11)) ∧
    2*(∑' k, energy r (k+11))≤(toQ twiceTail:ℝ) := by
  have hgeom := (summable_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).mul_left (geoQ:ℝ)
  have hs := Summable.of_nonneg_of_le (fun j => show 0≤energy r (j+50) by unfold energy; positivity)
    (far hr hR) hgeom
  have hall := (summable_nat_add_iff (f:=fun k => energy r (k+11)) 39).mp hs
  refine ⟨hall,?_⟩
  rw [← hall.sum_add_tsum_nat_add 39]
  have ht := hs.tsum_le_tsum (far hr hR) hgeom
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at ht
  norm_num at ht
  have hc : (2:ℝ)*((finiteQ:ℝ)+2*(geoQ:ℝ))≤(toQ twiceTail:ℝ) := by
    have hv := (Rat.cast_le (K:=ℝ)).mpr num
    push_cast at hv
    exact hv
  linarith only [finite_bound hr hR,ht,hc]

private def firstQ : ℚ := ∑ n ∈ range 11, upperRadius^n*(n:ℚ)^2*rootUp (n+1)
private theorem initial_num : firstQ + toQ twiceTail/2 < 216/100 := by decide +kernel

theorem actual_energy_sum {r : ℝ} (hr : 0≤r) (hR : r≤(upperRadius:ℝ)) :
    Summable (energy r) ∧ (∑' n, energy r n)<216/100 := by
  obtain ⟨hs,hh⟩ := actual_twice_tail hr hR
  have hall := (summable_nat_add_iff (f:=energy r) 11).mp hs
  have hfirst : ∑ n ∈ range 11, energy r n ≤ (firstQ:ℝ) := by
    have rpos : 0≤(upperRadius:ℝ) := by norm_num [upperRadius]
    unfold firstQ
    rw [Rat.cast_sum]
    apply Finset.sum_le_sum
    intro n hn
    have hsqrt := sqrt_le (n:=n+1) (by have := mem_range.mp hn; omega)
    unfold energy
    simp only [Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast]
    have heq : ((n:ℝ)+1)=((n+1:ℕ):ℝ) := by simp
    rw [heq]
    gcongr <;> positivity
  have hn : (firstQ:ℝ)+(toQ twiceTail:ℝ)/2<216/100 := by
    have h := (Rat.cast_lt (K:=ℝ)).mpr initial_num
    push_cast at h
    exact h
  refine ⟨hall,?_⟩
  rw [← hall.sum_add_tsum_nat_add 11]
  linarith only [hfirst,hh,hn]

#print axioms actual_energy_sum
#print axioms actual_twice_tail
end Bohr135.Axis
