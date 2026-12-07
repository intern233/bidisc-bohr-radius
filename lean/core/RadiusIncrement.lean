import RawSectorBase

namespace BidiscBohr.RawSector
open Bohr135.Bootstrap Original

private def monoWeight (s : ℝ) (i : ℕ × ℕ) : ℝ := s^i.1 * s^i.2

private theorem geomSum {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    HasSum (monoWeight s) ((1-s)⁻¹*(1-s)⁻¹) := by
  have h := summable_geometric_of_lt_one hs.1.le hs.2
  have hh := h.mul_of_nonneg h (pow_nonneg hs.1.le) (pow_nonneg hs.1.le)
  have v := h.tsum_mul_tsum h hh
  rw [tsum_geometric_of_lt_one hs.1.le hs.2] at v
  exact v.symm ▸ hh.hasSum

theorem radial_increment {θ r s : ℝ} (hθ : θ ∈ angles)
    (hr : r ∈ Set.Ioo (0:ℝ) 1) (hs : s ∈ Set.Ioo (0:ℝ) 1) (hrs : r ≤ s) :
    phi s θ - phi r θ ≤ 2*((1-s)⁻¹*(1-s)⁻¹-(1-r)⁻¹*(1-r)⁻¹) := by
  have a := (phi_summable family_uniform_envelope hs hθ).hasSum.sub
    (phi_summable family_uniform_envelope hr hθ).hasSum
  have b := (geomSum hs).sub (geomSum hr)
  have le := hasSum_le (f := fun i => weight (coeff θ) s i - weight (coeff θ) r i)
    (g := fun i => monoWeight s i - monoWeight r i) (fun i => by
      dsimp [weight,monoWeight]
      rw [←pow_add,←pow_add,←mul_sub]
      exact mul_le_of_le_one_left (sub_nonneg.mpr (pow_le_pow_left₀ hr.1.le hrs _))
        (family_coeff_le_one θ _ _)) a b
  unfold phi
  linarith only [le]

theorem exterior_at_sharp_radii {θ r : ℝ} (hθ : θ ∈ angles) (hr : r ∈ Set.Icc lo hi)
    (hsmall : phi (rQ:ℝ) θ ≤ (99989/100000:ℝ) + 84*(radiusQ:ℝ)^21) :
    phi r θ < 99997/100000 := by
  have h0 : (rQ:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num [rQ]
  have h1 : (radiusQ:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num [radiusQ]
  have h2 : (rQ:ℝ) ≤ (radiusQ:ℝ) := by norm_num [radiusQ,rQ]
  have h3 : r < (radiusQ:ℝ) := hr.2.trans_lt (by norm_num [hi,lowerNumerator,radiusQ])
  have hs := phi_strict_in_radius θ (endpoints_ordered.1.le.trans hr.1) h3
    (phi_summable family_uniform_envelope h1 hθ)
  have inc := radial_increment hθ h0 h1 h2
  have num : (99989/100000:ℝ) + 84*(radiusQ:ℝ)^21 +
      2*((1-(radiusQ:ℝ))⁻¹*(1-(radiusQ:ℝ))⁻¹-(1-(rQ:ℝ))⁻¹*(1-(rQ:ℝ))⁻¹) < 99997/100000 := by
    norm_num [radiusQ,rQ]
  linarith only [hsmall,inc,hs,num]

#print axioms exterior_at_sharp_radii
end BidiscBohr.RawSector
