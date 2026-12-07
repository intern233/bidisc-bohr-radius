import TorusFourier
open scoped ComplexConjugate
namespace BidiscBohr.TorusCertificate
noncomputable section

private theorem ipow_mod (n : ℕ) : Complex.I ^ n = Complex.I ^ (n%4) := by
  have h : Complex.I^4=1 := by rw [show 4=2*2 by decide,pow_mul,Complex.I_sq]; norm_num
  conv_lhs => rw [← Nat.mod_add_div n 4,pow_add,pow_mul,h,one_pow,mul_one]

private theorem quarter_expr (m : Mode) (a b : ℕ) (z w : ℂ) :
    (Complex.I^a*z)^m.j*(if m.neg then conj ((Complex.I^b*w)^m.k) else (Complex.I^b*w)^m.k) =
    Complex.I^(quarter m a b)*(z^m.j*(if m.neg then conj (w^m.k) else w^m.k)) := by
  have h3 : conj Complex.I=Complex.I^3 := by rw [pow_succ,Complex.I_sq,Complex.conj_I]; ring
  cases h : m.neg
  · simp only [h,Bool.false_eq_true,if_false,mul_pow,← pow_mul]
    rw [mul_mul_mul_comm,← pow_add,ipow_mod (a*m.j+b*m.k)]
    simp [quarter,h,Nat.mul_comm]
  · simp only [h,if_true,mul_pow,map_mul,map_pow,h3,← pow_mul]
    rw [mul_mul_mul_comm,← pow_add,ipow_mod (a*m.j+3*(b*m.k))]
    simp [quarter,h,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]

private theorem rot_eval (c s : ℤ) (r : ℕ) (hr : r<4) (z : ℂ) :
    ((rotate c s r).1:ℝ)*z.re + ((rotate c s r).2:ℝ)*z.im =
      (c:ℝ)*(Complex.I^r*z).re + (s:ℝ)*(Complex.I^r*z).im := by
  interval_cases r <;> simp [rotate,pow_succ,Complex.I_sq,Complex.mul_re,Complex.mul_im] <;> ring

theorem mode_evaluation (m : Mode) (a b : ℕ) {e f g h : ℕ} {X Y : Axis}
    (hX : AxisVerified e f X) (hY : AxisVerified g h Y) {u v x y : ℝ}
    (hu : 0≤u) (hv : 0≤v) (hx : 0≤x) (hy : 0≤y) (huv : u+v=1) (hxy : x+y=1)
    (hj : m.j≤12) (hk : m.k≤12) :
    realCombine (m.atoms a b) (fun s => axisValue X s u v) (fun s => axisValue Y s x y) =
      (axisEval X 0 u v).re * (axisEval Y 0 x y).re *
      expression m (Complex.I^a*orbit e f u v) (Complex.I^b*orbit g h x y) := by
  let A := (axisEval X 0 u v).re
  let B := (axisEval Y 0 x y).re
  have hA : axisEval X 0 u v = (A:ℂ) := Complex.ext rfl (positive_axis_scale hX hu hv huv).2
  have hB : axisEval Y 0 x y = (B:ℂ) := Complex.ext rfl (positive_axis_scale hY hx hy hxy).2
  have hP := axis_powers hX huv m.j hj
  have hQ := axis_powers hY hxy m.k hk
  rw [hA] at hP; rw [hB] at hQ
  have ex := ev2 X m.j u v
  have ey := ev2 Y m.k x y
  unfold expression
  rw [quarter_expr]
  dsimp only
  have hr : quarter m a b<4 := Nat.mod_lt _ (by decide)
  rw [← rot_eval m.c m.s (quarter m a b) hr]
  cases hn : m.neg <;>
    simp only [Mode.atoms,hn,Bool.false_eq_true,if_false,if_true,realCombine,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,ex.1,ex.2,ey.1,ey.2,hP,hQ,Int.cast_neg,
      Int.cast_one,Int.cast_mul,neg_neg,one_mul,zero_add,add_zero,neg_one_mul,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,
      zero_mul,sub_zero,add_zero,zero_add] <;> dsimp only [A,B] <;> ring

end
end BidiscBohr.TorusCertificate
