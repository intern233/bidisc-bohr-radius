import SignedMassStability
noncomputable section
namespace BidiscBohr.SupportLayers
open Bidisc.Agler Bohr135.Polar Optim.BohrRadius
open scoped ComplexConjugate

/-- Independent circle rotations and optional Schwarz reflection of the input
function, stated on every point of the open bidisc. -/
def CenteredOrbit (H : ℂ × ℂ → ℂ) (θ : ℝ) : Prop :=
  ∃ (c d : ℂ) (mirror : Bool), ‖c‖=1 ∧ ‖d‖=1 ∧
    ∀ p : DiscData,
      (if mirror then conj (H (c*conj p.val.1,d*conj p.val.2))
       else H (c*p.val.1,d*p.val.2))=1+2*Original.hTheta θ p.val

theorem original_centered_orbit {H G : ℂ × ℂ → ℂ} {b weight : ℕ → ℕ → ℂ} {θ t : ℝ}
    (u v : ℂ) (hu : ‖u‖=1) (hv : ‖v‖=1) (Grot : ∀ p, G p=H (u*p.1,v*p.2))
    (α β : ℂˣ) (hα : ‖(α:ℂ)‖=1) (hβ : ‖(β:ℂ)‖=1)
    (M : SignedModel (fun p => G (rotateInput α β p)) b weight θ t)
    (he : ∀ p : DiscData, M.scalar p.val=1+2*Original.hTheta θ p.val) :
    CenteredOrbit H θ := by
  refine ⟨u*(↑α⁻¹:ℂ),v*(↑β⁻¹:ℂ),M.mirrored,by simp [norm_mul,hu,hα],by simp [norm_mul,hv,hβ],?_⟩
  intro p
  have h := he p
  rw [M.scalar_choice] at h
  cases em : M.mirrored
  · simp only [em,Bool.false_eq_true,if_false] at h ⊢
    simpa only [Grot,rotateInput,mul_assoc] using h
  · simp only [em,if_true] at h ⊢
    simpa only [reflectScalar,Grot,rotateInput,Prod.fst_star,Prod.snd_star,Complex.star_def,mul_assoc] using h

end BidiscBohr.SupportLayers
#print axioms BidiscBohr.SupportLayers.original_centered_orbit
