import SignedMassStability

noncomputable section
namespace BidiscBohr.SupportLayers
open Bidisc.Agler Bohr135.Polar Original
variable {H : ℂ × ℂ → ℂ} {coeff weight : ℕ → ℕ → ℂ} {θ t : ℝ}

/-- A near extremizer in the original signed matrix model has the stated
distances to the unique maximizing angle and symmetric Bloch state. -/
theorem signed_stability_of_weak_loss (M : SignedModel H coeff weight θ t) (hθ : θ∈angles)
    (ht : 0≤t) {ε : ℝ} (hε : 0<ε) (hs : ε≤1/10^9)
    (near : 1-ε≤2*signedMass M modelRadius)
    (strict : signedMass M modelRadius+t/1000≤familyMaximum modelRadius/2)
    (angular : ∀ x∈coreAngles, ∀ y∈coreAngles, IsMaxOn (phi modelRadius) angles x →
      (1/20:ℝ)*(y-x)^2 ≤ phi modelRadius x-phi modelRadius y) :
    let u := leftU (Real.cos θ) (Real.sin θ) M.v
    let q := leftQ (Real.cos θ) (Real.sin θ) M.v
    θ∈coreAngles ∧ t≤10000*ε ∧ 1-2*polarMass M modelRadius≤43001*ε ∧
    ∀ x∈angles, phi modelRadius x=familyMaximum modelRadius →
      |θ-x|<480*Real.sqrt ε ∧ Real.sqrt (u^2+q^2)<1500*Real.sqrt ε := by
  let u := leftU (Real.cos θ) (Real.sin θ) M.v
  let q := leftQ (Real.cos θ) (Real.sin θ) M.v
  let loss := 1-2*polarMass M modelRadius
  have umax := modelRadius_spec.2
  have rb : modelRadius≤(Support.R:ℝ) := certified_model_radius.2.le.trans (by norm_num [hi,lowerNumerator,Support.R])
  have br : modelRadius∈Set.Icc lo hi := ⟨certified_model_radius.1.le,certified_model_radius.2.le⟩
  obtain ⟨pb,pg⟩ := signed_polar_mass_bounds M hθ modelRadius_spec.1 rb
  change 2*polarMass M modelRadius+(modelRadius^2*Real.sin θ*(Real.cos θ)^2)*(u^2+q^2)≤phi modelRadius θ at pg
  have rt := modelRadius_spec.1.1
  have hS : 0≤Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
  have nonneg : 0≤(modelRadius^2*Real.sin θ*(Real.cos θ)^2)*(u^2+q^2) := by positivity
  have tight : t≤500*ε := by linarith only [near,strict,umax]
  have bl : loss≤ε+2*(2149/1000)*t := by dsimp only [loss]; linarith only [near,pb]
  have lo : loss≤2150*ε := by linarith only [bl,tight]
  have hin : θ∈coreAngles := by
    by_contra hh
    have e := RawSector.strict_exterior br hθ hh
    dsimp only [loss] at lo
    linarith only [lo,nonneg,pg,hs,e]
  obtain ⟨ψ,_,hψ,hbest⟩ := family_attains family_uniform_envelope modelRadius_spec.1
  have vmax := (hbest hθ).trans_eq (hψ.trans umax)
  have trig := Curvature.domain_trig (Curvature.core_subset_domain hin)
  have rlow : (3/10:ℝ) ≤ modelRadius := (show (3/10:ℝ)≤15141/50000 by norm_num).trans RawSector.modelRadius_gt_30282.le
  have pr : (1/50:ℝ) ≤ modelRadius^2*Real.sin θ*(Real.cos θ)^2 := calc
    _ ≤ (3/10:ℝ)^2*(1/2)*(7/10)^2 := by norm_num
    _ ≤ _ := by gcongr <;> first | exact rlow | exact trig.1 | exact trig.2 | norm_num
  have pl : 1/50*(u^2+q^2) ≤ loss := by
    have hp := mul_le_mul_of_nonneg_right pr (add_nonneg (sq_nonneg u) (sq_nonneg q))
    dsimp only [loss]
    linarith only [hp,pg,vmax]
  refine ⟨hin,by linarith only [tight,hε],by change loss≤_;linarith only [lo,hε],?_⟩
  intro x hx xmax
  have hm : IsMaxOn (phi modelRadius) angles x := fun _ hy => (hbest hy).trans_eq (hψ.trans xmax.symm)
  have hx' := RawSector.maximizing_angle_in_core br hx (fun z hz => hm hz)
  have hD := angular x hx' θ hin hm
  have curv : (1/20:ℝ)*(θ-x)^2≤loss := by dsimp only [loss];linarith only [hD,pg,nonneg,xmax,umax]
  have re := Real.sq_sqrt hε.le
  constructor
  · apply (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow,re];nlinarith only [curv,lo,hε]
  · apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),mul_pow,re];nlinarith only [pl,lo,hε]

theorem signed_stability_of_angular_loss (M : SignedModel H coeff weight θ t) (hθ : θ∈angles)
    (ht : 0≤t) {ε : ℝ} (hε : 0<ε) (hs : ε≤1/10^9)
    (near : 1-ε≤2*signedMass M modelRadius)
    (strict : signedMass M modelRadius+t/1000≤familyMaximum modelRadius/2)
    (angular : ∀ x∈coreAngles, ∀ y∈coreAngles, IsMaxOn (phi modelRadius) angles x →
      (19/100:ℝ)*(y-x)^2 ≤ phi modelRadius x-phi modelRadius y) :
    let u := leftU (Real.cos θ) (Real.sin θ) M.v
    let q := leftQ (Real.cos θ) (Real.sin θ) M.v
    θ∈coreAngles ∧ t≤10000*ε ∧ 1-2*polarMass M modelRadius≤43001*ε ∧
    ∀ x∈angles, phi modelRadius x=familyMaximum modelRadius →
      |θ-x|<480*Real.sqrt ε ∧ Real.sqrt (u^2+q^2)<1500*Real.sqrt ε := by
  apply signed_stability_of_weak_loss M hθ ht hε hs near strict
  intro x hx y hy hmax
  have h := angular x hx y hy hmax
  nlinarith only [h,sq_nonneg (y-x)]

end BidiscBohr.SupportLayers
#print axioms BidiscBohr.SupportLayers.signed_stability_of_weak_loss
#print axioms BidiscBohr.SupportLayers.signed_stability_of_angular_loss
