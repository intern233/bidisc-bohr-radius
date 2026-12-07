import ActiveObservations
import PlanePadding
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
noncomputable section
open scoped InnerProductSpace
namespace Bidisc.Agler
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Canonical copy of a genuine coefficient Hilbert space in its padded channel. -/
def halfEmbed (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] : E →ₗᵢ[ℂ] PaddedHalf E where
  toFun x := WithLp.toLp 2 (WithLp.toLp 2 (x,0),0)
  map_add' x y := by
    apply (WithLp.equiv 2 _).injective; apply Prod.ext
    · apply (WithLp.equiv 2 _).injective; exact Prod.ext rfl (zero_add _).symm
    · exact (zero_add _).symm
  map_smul' z x := by
    apply (WithLp.equiv 2 _).injective; apply Prod.ext
    · apply (WithLp.equiv 2 _).injective; exact Prod.ext rfl (smul_zero z).symm
    · exact (smul_zero z).symm
  norm_map' x := by
    change ‖WithLp.toLp 2 (WithLp.toLp 2 (x,(0:E)),(0:ℂ))‖=‖x‖
    rw [WithLp.norm_toLp_fst,WithLp.norm_toLp_fst]

theorem half_projected_norm (u x : E) (hu : ‖u‖=1) :
    ‖halfEmbed E x - ⟪halfEmbed E u,halfEmbed E x⟫_ℂ • halfEmbed E u‖ =
      ‖x-(ℂ ∙ u).starProjection x‖ := by
  rw [(halfEmbed E).inner_map_map,← map_smul,← map_sub,(halfEmbed E).norm_map,
    Submodule.starProjection_unit_singleton ℂ hu]

variable [CompleteSpace E] [CompleteSpace F]

def featurePlane (e : E) (f : F) (he : ‖e‖=1) (hf : ‖f‖=1) : Plane →ₗᵢ[ℂ] PaddedSpace E F :=
  activeMap (halfEmbed E e) (halfEmbed F f) (((halfEmbed E).norm_map e).trans he)
    (((halfEmbed F).norm_map f).trans hf)

/-- The ambient exterior norm squared is exactly the sum of the two
coefficient-observation residuals, with no contribution from spare directions. -/
theorem padded_exterior (e : E) (f : F) (he : ‖e‖=1) (hf : ‖f‖=1) (x : E) (y : F) :
    let J := featurePlane e f he hf
    let v : PaddedSpace E F := WithLp.toLp 2 (halfEmbed E x,halfEmbed F y)
    ‖v-activeProj J v‖^2=‖x-(ℂ ∙ e).starProjection x‖^2+‖y-(ℂ ∙ f).starProjection y‖^2 := by
  dsimp only
  rw [featurePlane,exterior_observations]
  exact congrArg₂ (· + ·) (congrArg (· ^ 2) (half_projected_norm e x he))
    (congrArg (· ^ 2) (half_projected_norm f y hf))

#print axioms padded_exterior
end Bidisc.Agler
