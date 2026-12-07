import AngleJet

namespace BidiscBohr

noncomputable def symMagnitudeD (j k : ℕ) (t : ℝ) : ℝ :=
  (symmetricReal j k t * symDReal j k t + symmetricImag j k t * symDImag j k t) /
    symMagnitude j k t
noncomputable def symMagnitudeDD (j k : ℕ) (t : ℝ) : ℝ :=
  ((symDReal j k t)^2+(symDImag j k t)^2+
    (symmetricReal j k t*symDDReal j k t+symmetricImag j k t*symDDImag j k t)
       -(symMagnitudeD j k t)^2) / symMagnitude j k t

theorem symMagnitude_sq (j k : ℕ) (t : ℝ) : (symMagnitude j k t)^2 =
    (symmetricReal j k t)^2+(symmetricImag j k t)^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem symMagnitude_derivative (j k : ℕ) (hn : j+k≠0) (t : ℝ)
    (hs : Real.sin t≠0) (hc : Real.cos t≠0) :
    HasDerivAt (symMagnitude j k) (symMagnitudeD j k t) t := by
  obtain ⟨hu,hv⟩ := symJet_first j k hn t hs hc
  have hp := symMagnitude_pos j k hn t hs hc
  have hnz : (symmetricReal j k t)^2+(symmetricImag j k t)^2 ≠ 0 := by
    rw [← symMagnitude_sq]
    exact pow_ne_zero _ hp.ne'
  have h := ((hu.pow 2).add (hv.pow 2)).sqrt hnz
  convert! h using 1
  dsimp only [symMagnitudeD,symMagnitude,Pi.pow_apply,Pi.add_apply]
  norm_num
  ring

theorem symMagnitudeD_derivative (j k : ℕ) (hn : j+k≠0) (t : ℝ)
    (hs : Real.sin t≠0) (hc : Real.cos t≠0) :
    HasDerivAt (symMagnitudeD j k) (symMagnitudeDD j k t) t := by
  obtain ⟨hu,hv⟩ := symJet_first j k hn t hs hc
  obtain ⟨huu,hvv⟩ := symJet_second j k hn t hs hc
  have hm := symMagnitude_derivative j k hn t hs hc
  have hp := symMagnitude_pos j k hn t hs hc
  have h := ((hu.mul huu).add (hv.mul hvv)).div hm hp.ne'
  convert! h using 1
  dsimp only [symMagnitudeDD,symMagnitudeD,Pi.mul_apply,Pi.add_apply]
  field_simp [hp.ne']
  ring

private theorem dot_bound (x y a b T m : ℝ) (hm : 0≤m) (hT : 0≤T)
    (hxy : x^2+y^2=m^2) (hab : a^2+b^2 ≤ T^2*m^2) :
    |x*a+y*b| ≤ T*m^2 := by
  have h := mul_le_mul_of_nonneg_left hab (sq_nonneg m)
  rw [←hxy] at h
  have hsum : (x*a+y*b)^2 ≤ (T*m^2)^2 := by
    calc
      (x*a+y*b)^2 ≤ (x^2+y^2)*(a^2+b^2) := by nlinarith only [sq_nonneg (x*b-y*a)]
      _ ≤ (x^2+y^2)*(T^2*(x^2+y^2)) := h
      _ = _ := by rw [hxy]; ring
  rw [← sq_abs (x*a+y*b)] at hsum
  exact le_of_sq_le_sq hsum (mul_nonneg hT (sq_nonneg m))

theorem symJet_speed_of_trig (j k : ℕ) (hn : j+k≠0) (t : ℝ)
    (hs : 1/2≤Real.sin t) (hc : 7/10≤Real.cos t) :
    (symDReal j k t)^2+(symDImag j k t)^2 ≤
      (4*((j:ℝ)+k))^2*(symMagnitude j k t)^2 := by
  rw [symMagnitude_sq]
  have hN : 1 ≤ (j:ℝ)+k := by exact_mod_cast (by omega : 1 ≤ j+k)
  have hd : ((j:ℝ)-k)^2 ≤ ((j:ℝ)+k)^2 := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (Nat.cast_nonneg (α:=ℝ) k)]
  exact ode_matrix_sq_bound _ _ _ _ _ _ hN hd hs hc

theorem symMagnitudeD_bound_of_trig (j k : ℕ) (hn : j+k≠0) (t : ℝ) (hs : 1/2≤Real.sin t) (hc : 7/10≤Real.cos t) :
    |symMagnitudeD j k t| ≤ 4*((j:ℝ)+k)*symMagnitude j k t := by
  have hm := symMagnitude_pos j k hn t (by linarith) (by linarith)
  have H := symJet_speed_of_trig j k hn t hs hc
  have h := dot_bound _ _ _ _ _ _ hm.le (by positivity) (symMagnitude_sq j k t).symm H
  rw [symMagnitudeD,abs_div,abs_of_pos hm,div_le_iff₀ hm]
  convert! h using 1 <;> ring

private theorem accel_dot (j k : ℕ) (hn : j+k≠0) (t : ℝ)
    (hs : 1/2≤Real.sin t) (hc : 7/10≤Real.cos t) :
    |symmetricReal j k t*symDDReal j k t + symmetricImag j k t*symDDImag j k t| ≤
      ((4*((j:ℝ)+k))^2+16*((j:ℝ)+k))*(symMagnitude j k t)^2 := by
  let n := (j:ℝ)+k
  let d := (j:ℝ)-k
  let u := symmetricReal j k t
  let v := symmetricImag j k t
  let du := symDReal j k t
  let dv := symDImag j k t
  let m := symMagnitude j k t
  let b := odeB n d t
  let a := odeA t
  let bp := odeBprime n d t
  let ap := odeAprime t
  have hn1 : 1≤n := by dsimp [n]; exact_mod_cast (by omega : 1≤j+k)
  have hd : d^2≤n^2 := by
    dsimp [d,n]
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (Nat.cast_nonneg (α:=ℝ) k)]
  have hm : 0<m := symMagnitude_pos j k hn t (by linarith) (by linarith)
  have hsq : u^2+v^2=m^2 := (symMagnitude_sq j k t).symm
  have hspeed : du^2+dv^2≤(4*n)^2*m^2 := symJet_speed_of_trig j k hn t hs hc
  have hM : (-n*dv)^2+(b*du+a*dv)^2 ≤ (4*n)^2*(du^2+dv^2) :=
    ode_matrix_sq_bound _ _ _ _ _ _ hn1 hd hs hc
  have hMM : (-n*dv)^2+(b*du+a*dv)^2 ≤ ((4*n)^2)^2*m^2 := by
    calc
      _ ≤ (4*n)^2*((4*n)^2*m^2) := hM.trans (mul_le_mul_of_nonneg_left hspeed (sq_nonneg _))
      _ = _ := by ring
  have hB : (bp*u+ap*v)^2 ≤ (16*n)^2*m^2 := by
    rw [← hsq]
    convert! ode_matrix_prime_sq_bound n d (Real.sin t) (Real.cos t) u v hn1 hd hs hc
      (Real.sin_le_one _) (Real.sin_sq_add_cos_sq _) using 1
    dsimp only [bp,ap,odeBprime,odeAprime]
    ring
  have h1 := dot_bound u v (-n*dv) (b*du+a*dv) ((4*n)^2) m hm.le (sq_nonneg _) hsq hMM
  have h2 := dot_bound u v 0 (bp*u+ap*v) (16*n) m hm.le (by linarith) hsq (by simpa using hB)
  change |u*(-n*dv)+v*(b*du+a*dv+(bp*u+ap*v))| ≤ ((4*n)^2+16*n)*m^2
  calc
    _ = |(u*(-n*dv)+v*(b*du+a*dv))+(u*0+v*(bp*u+ap*v))| := congrArg abs (by ring)
    _ ≤ _ := abs_add_le _ _
    _ ≤ ((4*n)^2)*m^2+(16*n)*m^2 := add_le_add h1 h2
    _ = _ := by ring

theorem symMagnitudeDD_bound_of_trig (j k : ℕ) (hn : j+k≠0) (t : ℝ)
    (hs : 1/2≤Real.sin t) (hc : 7/10≤Real.cos t) :
    |symMagnitudeDD j k t| ≤ (40*((j:ℝ)+k)^2+16*((j:ℝ)+k))*symMagnitude j k t := by
  let n := (j:ℝ)+k
  let u := symmetricReal j k t
  let v := symmetricImag j k t
  let du := symDReal j k t
  let dv := symDImag j k t
  let m := symMagnitude j k t
  let md := symMagnitudeD j k t
  let accel := u*symDDReal j k t+v*symDDImag j k t
  have hm : 0<m := symMagnitude_pos j k hn t (by linarith) (by linarith)
  have hm0 : m≠0 := hm.ne'
  have hsq : u^2+v^2=m^2 := (symMagnitude_sq j k t).symm
  have hs1 : du^2+dv^2≤(4*n)^2*m^2 := symJet_speed_of_trig j k hn t hs hc
  have hacc : |accel|≤((4*n)^2+16*n)*m^2 := accel_dot j k hn t hs hc
  have hmd : md*m=u*du+v*dv := div_mul_cancel₀ _ hm0
  have hmd2 : md^2≤du^2+dv^2 := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hm)).mp
    calc
      md^2*m^2 = (u*du+v*dv)^2 := by rw [←mul_pow,hmd]
      _ ≤ (u^2+v^2)*(du^2+dv^2) := by nlinarith only [sq_nonneg (u*dv-v*du)]
      _ = (du^2+dv^2)*m^2 := by rw [hsq]; ring
  change |(du^2+dv^2+accel-md^2)/m|≤(40*n^2+16*n)*m
  rw [abs_div,abs_of_pos hm,div_le_iff₀ hm]
  obtain ⟨hal,hau⟩ := abs_le.mp hacc
  have hpos := mul_nonneg (sq_nonneg n) (sq_nonneg m)
  apply abs_le.mpr
  constructor <;> nlinarith only [hal,hau,hmd2,hs1,hpos,sq_nonneg md]

end BidiscBohr
