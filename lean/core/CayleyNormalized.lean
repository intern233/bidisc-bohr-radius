import PositiveRealReduction

noncomputable section
namespace Bidisc.Agler
open Optim.BohrRadius Optim.BohrRadius.PositiveReal

abbrev DiscData := ↥unitBidisc

def schurTransform (H : ℂ × ℂ → ℂ) (p : ℂ × ℂ) := (H p-1)/(H p+1)

theorem plus_one_ne_zero {H : ℂ × ℂ → ℂ} (h : Normalized H) (p : DiscData) :
    H p + 1 ≠ 0 := by
  intro he
  have hre := congrArg Complex.re he
  simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at hre
  linarith [h.2.2 p p.property]

theorem cayley_isSchur {H : ℂ × ℂ → ℂ} (h : Normalized H) :
    IsSchur (schurTransform H) := by
  constructor
  · apply (h.1.sub analyticOn_const).div (h.1.add analyticOn_const)
    intro p hp
    exact plus_one_ne_zero h ⟨p,hp⟩
  · intro p hp
    rw [schurTransform,norm_div,div_le_one (norm_pos_iff.mpr (plus_one_ne_zero h ⟨p,hp⟩))]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,sub_zero,add_zero]
    linarith only [h.2.2 p hp]

end Bidisc.Agler
#print axioms Bidisc.Agler.cayley_isSchur
