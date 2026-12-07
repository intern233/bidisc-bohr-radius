import JoinedFeatures
import PaddedObservation
import ActiveCorner
noncomputable section
set_option maxHeartbeats 2400000
open Optim.BohrRadius Bidisc.Agler
open scoped InnerProductSpace
namespace Bidisc.CoeffGram
variable {H : Pt → ℂ} {a : Coeff} {K L : Bidisc.Agler.Kernel DiscData}
  [Fact K.PosSemidef] [Fact L.PosSemidef]

/-- The true sum of the two coordinatewise projection residuals of each
observed jet equals its weighted diagonal defect for H's original compression. -/
theorem JoinedFeatures.weighted_defects (J₀ : JoinedFeatures H a K L)
    (e : RKHS.OfKernel K) (f : RKHS.OfKernel L) (he : ‖e‖=1) (hf : ‖f‖=1)
    (r s : ℂ) (hr : r • e = J₀.b 0 0) (hs : s • f = J₀.c 0 0) :
    let M := featurePlane e f he hf
    let T := compression (padUnitary J₀.U) M
    ‖J₀.b 1 0-(ℂ ∙ e).starProjection (J₀.b 1 0)‖^2+
      ‖J₀.c 1 0-(ℂ ∙ f).starProjection (J₀.c 1 0)‖^2 =
      ‖r‖^2*(1-‖T (WithLp.toLp 2 (1,0))‖^2) ∧
    ‖J₀.b 0 1-(ℂ ∙ e).starProjection (J₀.b 0 1)‖^2+
      ‖J₀.c 0 1-(ℂ ∙ f).starProjection (J₀.c 0 1)‖^2 =
      ‖s‖^2*(1-‖T (WithLp.toLp 2 (0,1))‖^2) := by
  let M := featurePlane e f he hf
  let E := RKHS.OfKernel K
  let F := RKHS.OfKernel L
  let e₁ : Plane := WithLp.toLp 2 (1,0)
  let e₂ : Plane := WithLp.toLp 2 (0,1)
  have he₁ : ‖e₁‖=1 := by change ‖WithLp.toLp 2 ((1:ℂ),(0:ℂ))‖=1; rw [WithLp.norm_toLp_fst,norm_one]
  have he₂ : ‖e₂‖=1 := by change ‖WithLp.toLp 2 ((0:ℂ),(1:ℂ))‖=1; rw [WithLp.norm_toLp_snd,norm_one]
  have input₁ : M (r • e₁)=pad (injectFirst (injectFirst (F:=F) (J₀.b 0 0))) := by
    change WithLp.toLp 2 ((r*1) • halfEmbed E e,(r*0) • halfEmbed F f) = _
    rw [mul_one,mul_zero,zero_smul,← map_smul,hr]; rfl
  have input₂ : M (s • e₂)=pad (injectFirst (injectSecond (E:=E) (J₀.c 0 0))) := by
    change WithLp.toLp 2 ((s*0) • halfEmbed E e,(s*1) • halfEmbed F f) = _
    rw [mul_zero,mul_one,zero_smul,← map_smul,hs]; rfl
  obtain ⟨_,_,hb₁,hb₂,hc₁,hc₂⟩ := J₀.first_jet
  have im₁ : padUnitary J₀.U (M (r • e₁)) =
      WithLp.toLp 2 (halfEmbed E (J₀.b 1 0),halfEmbed F (J₀.c 1 0)) := by
    rw [input₁,padUnitary_pad,full_first_column J₀.U _ J₀.unused₁,hb₁,hc₁]; rfl
  have im₂ : padUnitary J₀.U (M (s • e₂)) =
      WithLp.toLp 2 (halfEmbed E (J₀.b 0 1),halfEmbed F (J₀.c 0 1)) := by
    rw [input₂,padUnitary_pad,full_second_column J₀.U _ J₀.unused₂,hb₂,hc₂]; rfl
  have h₁ := weighted_column_residual (padUnitary J₀.U) M e₁ r
  have h₂ := weighted_column_residual (padUnitary J₀.U) M e₂ s
  rw [im₁,padded_exterior,he₁,one_pow] at h₁
  rw [im₂,padded_exterior,he₂,one_pow] at h₂
  exact ⟨h₁,h₂⟩

#print axioms JoinedFeatures.weighted_defects
end Bidisc.CoeffGram
