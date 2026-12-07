import PositiveRealReduction
open Optim.BohrRadius Optim.BohrRadius.PositiveReal Set
open scoped ComplexConjugate
noncomputable section
namespace Bidisc.CoeffGram
private theorem exists_phase (c : ℂ) : ∃ u : ℂ, ‖u‖=1 ∧ u*c=(‖c‖:ℂ) := by
  by_cases hc : c=0
  · exact ⟨1, by simp, by simp [hc]⟩
  have hcn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  refine ⟨conj c / (‖c‖:ℂ), ?_, ?_⟩
  · simp [Complex.norm_real,hcn]
  · rw [div_mul_eq_mul_div,mul_comm (conj c),Complex.mul_conj,← Complex.norm_mul_self_eq_normSq]
    push_cast
    field_simp

/-- Rotate the two input variables independently to make both linear coefficients
    real nonnegative. The rotation preserves holomorphy, normalization, and every
    homogeneous or finite coefficient majorant term-by-term. -/
theorem normalize_first {H : ℂ × ℂ → ℂ} {a : ℕ → ℕ → ℂ}
    (hH : Normalized H) (ha : HasBidiscCoefficients H a) :
    ∃ (u v : ℂ) (G : ℂ × ℂ → ℂ) (b : ℕ → ℕ → ℂ),
      ‖u‖=1 ∧ ‖v‖=1 ∧ (∀ p, G p=H (u*p.1,v*p.2)) ∧
      (∀ j k, b j k=a j k*u^j*v^k) ∧ Normalized G ∧ HasBidiscCoefficients G b ∧
      (∀ j k, ‖b j k‖=‖a j k‖) ∧ b 1 0=(‖a 1 0‖:ℂ) ∧ b 0 1=(‖a 0 1‖:ℂ) := by
  obtain ⟨u,hu,hu'⟩ := exists_phase (a 1 0)
  obtain ⟨v,hv,hv'⟩ := exists_phase (a 0 1)
  let G := fun p : ℂ × ℂ => H (u*p.1,v*p.2)
  let b := fun j k => a j k*u^j*v^k
  have map : MapsTo (fun p : ℂ × ℂ => (u*p.1,v*p.2)) unitBidisc unitBidisc := by
    intro p hp; change ‖u*p.1‖<1 ∧ ‖v*p.2‖<1
    simpa [unitBidisc,norm_mul,hu,hv] using hp
  refine ⟨u,v,G,b,hu,hv,fun _ => rfl,fun _ _ => rfl,?_,?_,?_,?_,?_⟩
  · refine ⟨hH.1.comp ((analyticOn_const.mul analyticOn_fst).prod (analyticOn_const.mul analyticOn_snd)) map,?_,fun p hp => hH.2.2 _ (map hp)⟩
    simp [G,hH.2.1]
  · obtain ⟨r,hr,hr1,hs⟩ := ha
    refine ⟨r,hr,hr1,fun z w hz hw => ?_⟩
    apply (hs (u*z) (v*w) (by simpa [norm_mul,hu] using hz) (by simpa [norm_mul,hv] using hw)).congr_fun
    intro i; simp only [b,mul_pow]; ring
  · intro j k; simp [b,norm_mul,norm_pow,hu,hv]
  · simpa [b,mul_comm] using hu'
  · simpa [b,mul_comm] using hv'

#print axioms normalize_first
end Bidisc.CoeffGram
