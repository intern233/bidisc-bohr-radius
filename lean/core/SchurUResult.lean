import SchurUJoined
import RawCubeLink
open Matrix
open Bidisc.CoeffGram BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen BidiscBohr.Certificate.FrozenPhase
noncomputable section
namespace BidiscBohr.SchurCert

private theorem cross_error (x a d : ℤ) (hd : 0<d) (h : (x*2^50-a*d).natAbs<d.natAbs) :
    ‖(x:ℂ)/(d:ℂ) - (a:ℂ)/2^50‖ < 1/(2:ℝ)^50 := by
  have he : |x*2^50-a*d| < |d| := by
    simpa only [Int.natCast_natAbs] using (Nat.cast_lt (α:=ℤ)).mpr h
  rw [abs_of_pos hd] at he
  have hr : |(x:ℝ)*2^50-(a:ℝ)*d|<(d:ℝ) := by exact_mod_cast he
  have hp : 0<(d:ℝ) := by exact_mod_cast hd
  have hneq : (d:ℝ)≠0 := hp.ne'
  have r : (x:ℝ)/d-(a:ℝ)/2^50=((x:ℝ)*2^50-a*d)/(d*2^50) := by field_simp
  have hc : (x:ℂ)/(d:ℂ)-(a:ℂ)/2^50 = (((x:ℝ)/d-(a:ℝ)/2^50:ℝ):ℂ) := by push_cast <;> rfl
  rw [hc,Complex.norm_real,Real.norm_eq_abs,r,abs_div,abs_of_pos (by positivity : 0<(d:ℝ)*2^50)]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_lt_mul_of_pos_right hr (by norm_num : (0:ℝ)<2^50)]

/-- The true finite dual shift of the original Z entries, in the first
direction, agrees with every supplied frozen active U-table to 2^-50. -/
theorem actual_U_enclosure (k : Fin 7) (i j : Fin 66) :
    ‖shiftDual (J true) (matrixMode ⟨k.val,by omega⟩) i j - (dyadicU k i j:ℂ)/2^50‖<1/(2:ℝ)^50 := by
  have h := (allUpTo_spec _ _).mp (u_replayed k i i.isLt) j j.isLt
  have ha := of_decide_eq_true h
  have hp : (0:ℤ)<uDen k := by unfold uDen; positivity
  have res := cross_error (uNumer k i j) (dyadicU k i j) (uDen k) hp ha
  rw [weighted_entry,cross_scale]
  simpa only [uNumer,uDen,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using res

#print axioms actual_U_enclosure
end BidiscBohr.SchurCert
