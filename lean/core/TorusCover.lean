import TorusAxis
open Bohr135.Sector
namespace BidiscBohr.TorusCertificate
noncomputable section

/-- A planar unit vector is a quarter turn of a first-quadrant unit vector. -/
theorem quadrant (z : ℂ) (hz : ‖z‖=1) :
    ∃ k : Fin 4, ∃ w : ℂ, z=Complex.I^((k:Fin 4):ℕ)*w ∧ 0≤w.re ∧ 0≤w.im ∧ ‖w‖=1 := by
  by_cases hx : 0≤z.re <;> by_cases hy : 0≤z.im
  · exact ⟨0,z,by simp,hx,hy,hz⟩
  · refine ⟨3,Complex.I*z,?_,?_,?_,?_⟩
    · change z=Complex.I^3*(Complex.I*z)
      rw [← mul_assoc,← pow_succ,show Complex.I^4=1 by rw [show 4=2*2 by decide,pow_mul,Complex.I_sq]; norm_num,one_mul]
    · simpa [Complex.mul_re] using neg_nonneg.mpr (le_of_not_ge hy)
    · simpa [Complex.mul_im] using hx
    · simp [norm_mul,hz]
  · refine ⟨1,-(Complex.I*z),?_,?_,?_,?_⟩
    · change z=Complex.I^1*(-(Complex.I*z))
      rw [pow_one,mul_neg,← mul_assoc,Complex.I_mul_I]; ring
    · simpa [Complex.mul_re] using hy
    · simpa [Complex.mul_im] using neg_nonneg.mpr (le_of_not_ge hx)
    · simp [norm_mul,hz]
  · refine ⟨2,-z,?_,?_,?_,by simp [hz]⟩
    · change z=Complex.I^2*(-z); rw [Complex.I_sq]; ring
    · simpa using neg_nonneg.mpr (le_of_not_ge hx)
    · simpa using neg_nonneg.mpr (le_of_not_ge hy)

theorem quarter_parameter {w : ℂ} (hu : 0≤w.re) (hv : 0≤w.im) (hn : ‖w‖=1) :
    ∃ t : ℝ, 0≤t ∧ t≤1 ∧ (1+t^2)*w.re=1-t^2 ∧ (1+t^2)*w.im=2*t := by
  have hsq : w.re^2+w.im^2=1 := by
    have h := Complex.sq_norm w
    rw [hn] at h
    simpa [Complex.normSq_apply,sq] using h.symm
  have hp : 0<1+w.re := by linarith
  have hi : w.im≤1 := (Complex.im_le_norm w).trans hn.le
  refine ⟨w.im/(1+w.re),div_nonneg hv hp.le,(div_le_one hp).mpr (by linarith),?_,?_⟩
  · field_simp; linear_combination (w.re+1)*hsq
  · field_simp; linear_combination w.im*hsq

theorem orbit_chart {a b : ℕ} {u v t : ℝ} (huv : u+v=1) (ht : (a:ℝ)*u+(b:ℝ)*v=32*t)
    {w : ℂ} (hr : (1+t^2)*w.re=1-t^2) (hi : (1+t^2)*w.im=2*t) : orbit a b u v=w := by
  unfold orbit
  apply (div_eq_iff (Complex.ofReal_ne_zero.mpr (eval_den_pos a b huv).ne')).2
  apply Complex.ext
  · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    rw [eval_cos _ _ huv,eval_den _ _ huv,ht]
    norm_num [q]; linear_combination -1024*hr
  · simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
    rw [eval_sin _ _ huv,eval_den _ _ huv,ht]
    norm_num [q]; linear_combination -1024*hi

theorem full_and_half_charts {w : ℂ} (hu : 0≤w.re) (hv : 0≤w.im) (hn : ‖w‖=1) :
    (∃ u v : ℝ, 0≤u ∧ 0≤v ∧ u+v=1 ∧ orbit 0 32 u v=w) ∧
    ((∃ u v : ℝ, 0≤u ∧ 0≤v ∧ u+v=1 ∧ orbit 0 16 u v=w) ∨
      ∃ u v : ℝ, 0≤u ∧ 0≤v ∧ u+v=1 ∧ orbit 16 32 u v=w) := by
  obtain ⟨t,h0,h1,hr,hi⟩ := quarter_parameter hu hv hn
  constructor
  · exact ⟨1-t,t,sub_nonneg.mpr h1,h0,by ring,orbit_chart (by ring) (by norm_num) hr hi⟩
  · by_cases h : t≤1/2
    · left; exact ⟨1-2*t,2*t,by linarith,by linarith,by ring,orbit_chart (by ring) (by norm_num; ring) hr hi⟩
    · right; exact ⟨2-2*t,2*t-1,by linarith,by linarith,by ring,orbit_chart (by ring) (by norm_num; ring) hr hi⟩

#print axioms full_and_half_charts
end
end BidiscBohr.TorusCertificate
