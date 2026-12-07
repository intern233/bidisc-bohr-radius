import SCRadialSupport
import Mathlib.MeasureTheory.Group.Integral
open MeasureTheory Matrix Optim.BohrRadius Optim.BohrRadius.PositiveReal
open scoped ComplexOrder ComplexConjugate
namespace BidiscBohr.SC
open TorusCertificate Support
noncomputable section
variable {T : ℝ} [Fact (0<T)]

private theorem integral_reflect {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] (f : Torus T → B) :
    (∫ x, f (-x) ∂probability T) = ∫ x, f x ∂probability T := by
  let μ := @AddCircle.haarAddCircle T _
  have hμ : Measure.map Neg.neg μ = μ := by
    change μ.neg = Measure.addHaarMeasure ⊤
    symm
    haveI : IsFiniteMeasure μ.neg := by change IsFiniteMeasure (Measure.map Neg.neg μ); infer_instance
    apply (Measure.addHaarMeasure_eq_iff _ _).mpr
    change Measure.map Neg.neg μ Set.univ=1
    rw [Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ, measure_univ]
  letI : (μ.prod μ).IsNegInvariant := ⟨by
    change Measure.map (Prod.map Neg.neg Neg.neg) (μ.prod μ) = μ.prod μ
    rw [← Measure.map_prod_map μ μ measurable_neg measurable_neg,hμ]⟩
  exact integral_neg_eq_self f (μ.prod μ)

private theorem char_reflect (a b : ℤ) (x : Torus T) :
    character a b (-x) = character (-a) (-b) x := by
  simp only [character,wave,Prod.fst_neg,Prod.snd_neg,_root_.fourier_apply,smul_neg,neg_smul]

theorem unit1_reflect (x : Torus T) : node1 (-x) = _root_.fourier (-1) x.1 := by
  simp only [node1,Prod.fst_neg,_root_.fourier_apply,smul_neg,neg_smul]
theorem unit2_reflect (x : Torus T) : node2 (-x) = _root_.fourier (-1) x.2 := by
  simp only [node2,Prod.snd_neg,_root_.fourier_apply,smul_neg,neg_smul]

theorem reflected_mixed_symbol_integral {P : Torus T → M}
    (hp : ∀ i j, Continuous (fun x => P x i j))
    (hm : ∀ i j (a b : ℤ), ((a<0 ∧ 0<b) ∨ (0<a ∧ b<0)) →
      (∫ x, character a b x*(P x i j) ∂probability T)=0) :
    (∫ x, pairing (mixedSymbol (_root_.fourier (-1) x.1) (_root_.fourier (-1) x.2)) (P x) ∂probability T)=0 := by
  let P' (x : Torus T) := P (-x)
  have h₁ (i j : Fin 2) : Continuous (fun x => P' x i j) := (hp i j).comp continuous_neg
  have h₂ (i j : Fin 2) (a b : ℤ) (h : (a<0 ∧ 0<b) ∨ (0<a ∧ b<0)) :
      (∫ x, character a b x*(P' x i j) ∂probability T)=0 := by
    rw [← integral_reflect (fun x => character a b x*P' x i j)]
    simp only [char_reflect,P',neg_neg]
    exact hm _ _ _ _ (by rcases h with h|h <;> omega)
  have hm' := mixed_symbol_integral h₁ h₂
  rw [← integral_reflect (fun x => pairing (mixedSymbol (node1 x) (node2 x)) (P' x))] at hm'
  simpa only [P',neg_neg,unit1_reflect,unit2_reflect] using hm'

#print axioms reflected_mixed_symbol_integral
end
end BidiscBohr.SC
