import SignedCoefficient
noncomputable section
namespace Bohr135.Polar
open Optim.BohrRadius Bidisc.Agler ComplexConjugate ContinuousLinearMap
open scoped InnerProductSpace

theorem rotation_norm_le (c s : ℝ) (hc : c^2+s^2=1) : ‖realRotation c s‖≤1 := by
  apply (realRotation c s).opNorm_le_bound zero_le_one
  intro x
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  change ‖(c:ℂ)*x.fst+(-(s:ℂ))*x.snd‖^2+‖(s:ℂ)*x.fst+(c:ℂ)*x.snd‖^2 ≤ ‖x.fst‖^2+‖x.snd‖^2
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im]
  apply le_of_eq
  linear_combination (x.fst.re^2+x.fst.im^2+x.snd.re^2+x.snd.im^2)*hc

def leftPolarValue (c s : ℝ) (v : Plane) (p : ℂ × ℂ) : ℂ :=
  ⟪v,(Ring.inverse (1-discPencil p*realRotation c s):PlaneEnd) v⟫_ℂ-1

/-- The 2-by-2 adjugate is verified on both genuine complex coordinates. -/
theorem left_polar_rational (c s : ℝ) (hcs : c^2+s^2=1) (v : Plane) (hv : ‖v‖=1)
    (p : DiscData) : leftPolarValue c s v p.val=leftRational c s v p.val := by
  let z := p.val.1
  let w := p.val.2
  let d := ratDen (-(c:ℂ)) (-(c:ℂ)) 1 z w
  let A := planeMatrix (1-(c:ℂ)*w) (-(s:ℂ)*z) ((s:ℂ)*w) (1-(c:ℂ)*z)
  let M := discPencil p.val*realRotation c s
  have hZ : ‖discPencil p.val‖<1 := (pencil_norm _ _).trans_lt (max_lt p.property.1 p.property.2)
  have hM : ‖M‖<1 := (norm_mul_le _ _).trans_lt
    ((mul_le_of_le_one_right (norm_nonneg _) (rotation_norm_le c s hcs)).trans_lt hZ)
  let D := Units.oneSub M hM
  have hD : (D:PlaneEnd)=1-M := Units.val_oneSub _ _
  have hc : (c:ℂ)^2+(s:ℂ)^2=1 := by exact_mod_cast hcs
  have adj (x : Plane) : (D:PlaneEnd) (A x)=d • x := by
    rw [hD]
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · change (1-(c:ℂ)*w)*x.fst+(-(s:ℂ)*z)*x.snd -z*((c:ℂ)*((1-(c:ℂ)*w)*x.fst+(-(s:ℂ)*z)*x.snd)+
          (-(s:ℂ))*((s:ℂ)*w*x.fst+(1-(c:ℂ)*z)*x.snd))=
        (1+(-(c:ℂ))*z+(-(c:ℂ))*w+1*z*w)*x.fst
      linear_combination z*w*x.fst*hc
    · change (s:ℂ)*w*x.fst+(1-(c:ℂ)*z)*x.snd-w*((s:ℂ)*((1-(c:ℂ)*w)*x.fst+(-(s:ℂ)*z)*x.snd)+
          (c:ℂ)*((s:ℂ)*w*x.fst+(1-(c:ℂ)*z)*x.snd))=
        (1+(-(c:ℂ))*z+(-(c:ℂ))*w+1*z*w)*x.snd
      linear_combination z*w*x.snd*hc
  have act (x : Plane) : A x=d • (↑D⁻¹:PlaneEnd) x := by
    have h := congrArg (fun y : Plane => (↑D⁻¹:PlaneEnd) y) (adj x)
    change (↑D⁻¹:PlaneEnd) ((D:PlaneEnd) (A x))= (↑D⁻¹:PlaneEnd) (d • x) at h
    rwa [← mul_apply_eq_comp,Units.inv_mul,one_apply_eq_self,map_smul] at h
  have dn : d ≠ 0 := by
    intro hd
    let y : Plane := WithLp.toLp 2 (0,1)
    have e := congrArg WithLp.snd (act y)
    rw [hd,zero_smul] at e
    change (s:ℂ)*w*0+(1-(c:ℂ)*z)*1=0 at e
    rw [mul_zero,zero_add,mul_one,sub_eq_zero] at e
    have n : ‖(c:ℂ)*z‖<1 := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      apply (mul_le_of_le_one_left (norm_nonneg _) ?_).trans_lt p.property.1
      exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs];nlinarith [sq_nonneg s])
    rw [← e,norm_one] at n
    exact lt_irrefl _ n
  have masses : ‖v.fst‖^2+‖v.snd‖^2=1 := by rw [← WithLp.prod_norm_sq_eq_of_L2,hv];norm_num
  have m : v.fst*conj v.fst+v.snd*conj v.snd=1 := by
    simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq];exact_mod_cast masses
  have num : ⟪v,A v⟫_ℂ-d =
      ratNum 0 (numZ c s (leftRightState v).fst (leftRightState v).snd)
        (numW c s (leftRightState v).fst (leftRightState v).snd) (-1) z w := by
    rw [WithLp.prod_inner_apply]
    change ((1-(c:ℂ)*w)*v.fst+(-(s:ℂ)*z)*v.snd)*conj v.fst+
      ((s:ℂ)*w*v.fst+(1-(c:ℂ)*z)*v.snd)*conj v.snd-d=
      ratNum 0 (numZ c s (conj v.fst) (-conj v.snd)) (numW c s (conj v.fst) (-conj v.snd)) (-1) z w
    simp only [d,ratDen,ratNum,numZ,numW,norm_neg,Complex.norm_conj,Complex.conj_conj,map_neg,
      ← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    linear_combination (1-(c:ℂ)*z-(c:ℂ)*w)*m
  have av := congrArg (fun x : Plane => ⟪v,x⟫_ℂ) (act v)
  change ⟪v,A v⟫_ℂ=⟪v,d • (↑D⁻¹:PlaneEnd) v⟫_ℂ at av
  rw [inner_smul_right] at av
  change ⟪v,(Ring.inverse (1-M):PlaneEnd) v⟫_ℂ-1= _/d
  rw [← hD,Ring.inverse_unit,eq_div_iff dn,← num,av];ring

theorem actual_signed_polar_coefficients (c s : ℝ) (hcs : c^2+s^2=1) (v : Plane) (hv : ‖v‖=1) (hy : stateY v≤0) :
    HasBidiscCoefficients (leftPolarValue c s v) (BidiscBohr.polarModelCoeff c s (leftU c s v) (leftQ c s v)) := by
  obtain ⟨r,hr,h1,hs⟩ := signed_rational_germ c s hcs v hv hy
  refine ⟨r,hr,h1,?_⟩
  intro z w hz hw
  let p : DiscData := ⟨(z,w),hz.trans_le h1,hw.trans_le h1⟩
  rw [show leftPolarValue c s v (z,w)=leftRational c s v (z,w) from left_polar_rational c s hcs v hv p]
  exact hs _ _ hz hw

end Bohr135.Polar
#print axioms Bohr135.Polar.actual_signed_polar_coefficients
