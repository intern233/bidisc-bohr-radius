import OriginalSignedBranch
import SignedModelClosure
import CurvatureLoss
import WeakCurvatureLoss
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace BidiscBohr.SupportLayers
open Original Bidisc.Agler Bidisc.CoeffGram Bohr135.Sector Bohr135.Polar Optim.BohrRadius Optim.BohrRadius.PositiveReal
open BidiscBohr.Certificate BidiscBohr.Certificate.Frozen Bohr135.Bootstrap
theorem margin_at_model_of_terminal (n : TerminalNumerics) : SignedMarginAtModel := by
  intro G b w θ t M hθ _ ht
  have hr : 30282450/100000000≤modelRadius ∧ modelRadius≤30282530/100000000 :=
    ⟨(show 30282450/100000000≤lo by norm_num [lo,lowerNumerator]).trans certified_model_radius.1.le,
     certified_model_radius.2.le.trans (by norm_num [hi,lowerNumerator])⟩
  exact (signed_mass_of_numerics n M hθ (by linarith only [ht]) hr).2

theorem model_angle_loss_of_curvature (c : InnerCurvature modelRadius) :
    ∀ x∈coreAngles, ∀ y∈coreAngles, IsMaxOn (phi modelRadius) angles x →
      (19/100:ℝ)*(y-x)^2≤phi modelRadius x-phi modelRadius y := by
  intro x hx y hy hmax
  exact curvature_angular_loss c hx hy hmax

theorem page_twelve_equality_of_tables
    (hr : ∀ b, (originalResidual b).PosSemidef) (hc : ∀ b k, (originalCube b k).PosSemidef)
    (ph : ∀ u : Fin 66 → ℂ, (∀ i, ‖u i‖=1) → u 1=1 → u 2=1 → FrozenPhaseAlternative u)
    (n : TerminalNumerics) {H : Pt→ℂ} {a : Coeff} (hH : Normalized H) (ha : HasBidiscCoefficients H a) :
    (∑' d,modelRadius^d*actualMass a d)=1 ↔
      ∃ θ∈angles, phi modelRadius θ=familyMaximum modelRadius ∧ CenteredOrbit H θ :=
  original_positive_equality hr hc ph (margin_at_model_of_terminal n) hH ha

theorem page_twelve_stability_of_tables
    (hr : ∀ b, (originalResidual b).PosSemidef) (hc : ∀ b k, (originalCube b k).PosSemidef)
    (ph : ∀ u : Fin 66 → ℂ, (∀ i, ‖u i‖=1) → u 1=1 → u 2=1 → FrozenPhaseAlternative u)
    (n : TerminalNumerics) {H : Pt→ℂ} {a : Coeff} (hH : Normalized H) (ha : HasBidiscCoefficients H a)
    {ε : ℝ} (hpos : 0<ε) (hε : ε≤1/1000000000) (near : 1-ε≤∑' d,modelRadius^d*actualMass a d) :
    ∃ w : WinnerData H a, let θ := w.θ
      let u := leftU (Real.cos θ) (Real.sin θ) w.M.v
      let q := leftQ (Real.cos θ) (Real.sin θ) w.M.v
      θ∈coreAngles ∧ w.t≤10000*ε ∧ 1-2*polarMass w.M modelRadius≤43001*ε ∧
      ∀ x∈angles, phi modelRadius x=familyMaximum modelRadius →
        |θ-x|<480*Real.sqrt ε ∧ Real.sqrt (u^2+q^2)<1500*Real.sqrt ε :=
  original_stability hr hc ph (margin_at_model_of_terminal n)
    (fun _ hx _ hy hm => verified_model_angle_loss hx hy hm) hH ha hpos hε near

end BidiscBohr.SupportLayers
#print axioms BidiscBohr.SupportLayers.margin_at_model_of_terminal
#print axioms BidiscBohr.SupportLayers.page_twelve_equality_of_tables
#print axioms BidiscBohr.SupportLayers.page_twelve_stability_of_tables
