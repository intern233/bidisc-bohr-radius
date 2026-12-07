import NearSigned
import OriginalOrbitMass
import NearWinner
import JoinedSignedReduction
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace BidiscBohr.SupportLayers
open Bidisc.Agler Bidisc.CoeffGram Bohr135.Polar Bohr135.Sector Optim.BohrRadius Optim.BohrRadius.PositiveReal Original
open BidiscBohr.Certificate BidiscBohr.Certificate.Frozen Bohr135.Bootstrap
set_option maxHeartbeats 1800000

/-- The strict conclusion of the page-ten comparison, taken at the single
radius where the centered family maximum is one. -/
def SignedMarginAtModel : Prop :=
  ∀ {G : ℂ × ℂ → ℂ} {b w : ℕ → ℕ → ℂ} {θ t : ℝ} (M : SignedModel G b w θ t),
    θ∈angles → 0≤t → t<45181/1000000000 → signedMass M modelRadius+t/1000≤familyMaximum modelRadius/2

structure WinnerData (H : Pt → ℂ) (a : Coeff) where
  G : Pt → ℂ
  b : Coeff
  θ : ℝ
  t : ℝ
  α : ℂˣ
  β : ℂˣ
  hα : ‖(α:ℂ)‖=1
  hβ : ‖(β:ℂ)‖=1
  hr : ∃ u v : ℂ, ‖u‖=1 ∧ ‖v‖=1 ∧ ∀ p, G p=H (u*p.1,v*p.2)
  hθ : θ∈angles
  ht : 0≤t
  hsmall : t<45181/1000000000
  M : SignedModel (fun p => G (rotateInput α β p)) (rotateCoeff α β b)
    (rotateSupport α β (fun _ _ => 0)) θ t
  norms : ∀ j k, ‖M.coeff j k‖=‖a j k‖
  reduced : t=0 → ∃ (K L : Kernel DiscData) (hK : Fact K.PosSemidef) (hL : Fact L.PosSemidef),
    letI := hK
    letI := hL
    ∃ (J : JoinedFeatures G b K L) (e : RKHS.OfKernel K) (f : RKHS.OfKernel L)
      (he : ‖e‖=1) (hf : ‖f‖=1), (‖J.b 0 0‖:ℂ) • e=J.b 0 0 ∧ (‖J.c 0 0‖:ℂ) • f=J.c 0 0 ∧
      Commute (activeProj (featurePlane e f he hf)) (padUnitary J.U).toContinuousLinearEquiv.toContinuousLinearMap

theorem original_near_witness
    (hr : ∀ b, (originalResidual b).PosSemidef) (hc : ∀ b k, (originalCube b k).PosSemidef)
    (hphase : ∀ u : Fin 66 → ℂ, (∀ i, ‖u i‖=1) → u 1=1 → u 2=1 → FrozenPhaseAlternative u)
    {H : Pt→ℂ} {a : Coeff} (hH : Normalized H) (ha : HasBidiscCoefficients H a)
    {ε : ℝ} (hε : ε≤1/1000000000) (near : 1-ε≤∑' n,modelRadius^n*actualMass a n) :
    Nonempty (WinnerData H a) := by
  have hwin := (near_implies_winning hH ha hε near).le
  obtain ⟨G,b,_,hb,hn,⟨u,v,hu,hv,he,_⟩,K,L,hK,hL,j⟩ :=
    oriented_winner_of_frozen_phases hr hc hphase hH ha hwin
  letI := hK
  letI := hL
  obtain ⟨J,hj⟩ := j
  obtain ⟨θ,t,α,β,hθ,hθ',ht,hsmall,hReduce,hα,hβ,M,hN,_,_⟩ :=
    J.signed_of_strong_with_reduction hb (fun _ _ => 0) hj
  refine ⟨⟨G,b,θ,t,α,β,hα,hβ,⟨u,v,hu,hv,he⟩,⟨hθ,hθ'⟩,ht,hsmall,M,
    fun j k => (hN j k).trans (hn j k),?_⟩⟩
  intro hz
  obtain ⟨e,f,he',hf',h₁,h₂,h₃⟩ := hReduce hz
  exact ⟨K,L,hK,hL,J,e,f,he',hf',h₁,h₂,h₃⟩

/-- Equality for arbitrary original H is equivalent to belonging, up to
independent rotations and Schwarz reflection, to the actual maximizing
rational family. -/
theorem original_positive_equality
    (hr : ∀ b, (originalResidual b).PosSemidef) (hc : ∀ b k, (originalCube b k).PosSemidef)
    (hphase : ∀ u : Fin 66 → ℂ, (∀ i, ‖u i‖=1) → u 1=1 → u 2=1 → FrozenPhaseAlternative u)
    (hm : SignedMarginAtModel) {H : Pt→ℂ} {a : Coeff} (hH : Normalized H) (ha : HasBidiscCoefficients H a) :
    (∑' n,modelRadius^n*actualMass a n)=1 ↔
      ∃ θ∈angles, phi modelRadius θ=familyMaximum modelRadius ∧ CenteredOrbit H θ := by
  constructor
  · intro h
    obtain ⟨w⟩ := original_near_witness hr hc hphase hH ha (ε:=0) (by norm_num) (by simpa only [sub_zero] using h.ge)
    have hd := hm w.M w.hθ w.ht w.hsmall
    have hnear : 1≤2*signedMass w.M modelRadius := h.ge.trans_eq (signed_original_mass w.M w.norms modelRadius)
    obtain ⟨_,eq,orb⟩ := signed_trace_threshold w.M w.hθ w.ht (by linarith only [hd,w.ht]) hnear
    obtain ⟨u,v,hu,hv,hG⟩ := w.hr
    exact ⟨w.θ,w.hθ,eq,original_centered_orbit u v hu hv hG w.α w.β w.hα w.hβ w.M orb⟩
  · rintro ⟨θ,hθ,hφ,hO⟩
    exact (original_mass_of_orbit ha hθ hO modelRadius_spec.1).trans (hφ.trans modelRadius_spec.2)

theorem original_stability
    (hr : ∀ b, (originalResidual b).PosSemidef) (hc : ∀ b k, (originalCube b k).PosSemidef)
    (hphase : ∀ u : Fin 66 → ℂ, (∀ i, ‖u i‖=1) → u 1=1 → u 2=1 → FrozenPhaseAlternative u)
    (hm : SignedMarginAtModel)
    (angular : ∀ x∈coreAngles, ∀ y∈coreAngles, IsMaxOn (phi modelRadius) angles x →
      (1/20:ℝ)*(y-x)^2≤phi modelRadius x-phi modelRadius y)
    {H : Pt→ℂ} {a : Coeff} (hH : Normalized H) (ha : HasBidiscCoefficients H a)
    {ε : ℝ} (hpos : 0<ε) (hε : ε≤1/1000000000) (near : 1-ε≤∑' n,modelRadius^n*actualMass a n) :
    ∃ w : WinnerData H a, let θ := w.θ
      let u := leftU (Real.cos θ) (Real.sin θ) w.M.v
      let q := leftQ (Real.cos θ) (Real.sin θ) w.M.v
      θ∈coreAngles ∧ w.t≤10000*ε ∧ 1-2*polarMass w.M modelRadius≤43001*ε ∧
      ∀ x∈angles, phi modelRadius x=familyMaximum modelRadius →
        |θ-x|<480*Real.sqrt ε ∧ Real.sqrt (u^2+q^2)<1500*Real.sqrt ε := by
  obtain ⟨w⟩ := original_near_witness hr hc hphase hH ha hε near
  refine ⟨w,signed_stability_of_weak_loss w.M w.hθ w.ht hpos (by convert hε using 1 <;> norm_num)
    (near.trans_eq (signed_original_mass w.M w.norms modelRadius)) (hm w.M w.hθ w.ht w.hsmall) angular⟩

end BidiscBohr.SupportLayers
#print axioms BidiscBohr.SupportLayers.original_positive_equality
#print axioms BidiscBohr.SupportLayers.original_stability
