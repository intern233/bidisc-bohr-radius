import GermUnique
import FeatureGerm
import GramData
noncomputable section
open Optim.BohrRadius Set
open scoped InnerProductSpace
namespace Bidisc.CoeffGram
abbrev Coeff := ℕ → ℕ → ℂ

def constCoeff (t : ℂ) (j k : ℕ) := if (j,k)=(0,0) then t else 0

def shiftCoeff (first : Bool) (a : Coeff) (j k : ℕ) : ℂ :=
  if first then (if 0 < j then a (j-1) k else 0) else (if 0 < k then a j (k-1) else 0)

theorem germ_const (t : ℂ) : HasBidiscCoefficients (fun _ => t) (constCoeff t) := by
  refine ⟨1,zero_lt_one,le_rfl,fun z w _ _ => ?_⟩
  apply (hasSum_ite_eq (0,0) t).congr_fun
  rintro ⟨j,k⟩; cases j <;> cases k <;> simp [constCoeff]

theorem germ_congr {f g : ℂ × ℂ → ℂ} {a : Coeff} (ha : HasBidiscCoefficients f a)
    (he : ∀ p ∈ unitBidisc, f p = g p) : HasBidiscCoefficients g a := by
  obtain ⟨r,hr,hr1,hs⟩ := ha
  exact ⟨r,hr,hr1,fun z w hz hw => he (z,w) ⟨hz.trans_le hr1,hw.trans_le hr1⟩ ▸ hs z w hz hw⟩

theorem germ_add {f g : ℂ × ℂ → ℂ} {a b : Coeff} (hf : HasBidiscCoefficients f a) (hg : HasBidiscCoefficients g b) :
    HasBidiscCoefficients (fun p => f p + g p) (fun j k => a j k + b j k) := by
  obtain ⟨r,hr,hr1,hR⟩ := hf; obtain ⟨t,ht,_,hT⟩ := hg
  refine ⟨min r t,lt_min hr ht,(min_le_left _ _).trans hr1,fun z w hz hw => ?_⟩
  simpa only [add_mul] using (hR z w (lt_min_iff.mp hz).1 (lt_min_iff.mp hw).1).add (hT z w (lt_min_iff.mp hz).2 (lt_min_iff.mp hw).2)

theorem germ_scale {f : ℂ × ℂ → ℂ} {a : Coeff} (hf : HasBidiscCoefficients f a) (t : ℂ) :
    HasBidiscCoefficients (fun p => t * f p) (fun j k => t * a j k) := by
  obtain ⟨r,hr,hr1,hs⟩ := hf
  refine ⟨r,hr,hr1,fun z w hz hw => ?_⟩
  simpa only [mul_assoc] using (hs z w hz hw).mul_left t

theorem germ_shift {f : ℂ × ℂ → ℂ} {a : Coeff} (hf : HasBidiscCoefficients f a) (first : Bool) :
    HasBidiscCoefficients (fun p => (if first then p.1 else p.2) * f p) (shiftCoeff first a) := by
  obtain ⟨r,hr,hr1,hs⟩ := hf
  refine ⟨r,hr,hr1,fun z w hz hw => ?_⟩
  cases first
  · let g (i : Multi) : Multi := (i.1,i.2+1)
    have hg : Function.Injective g := by rintro ⟨j,k⟩ ⟨l,m⟩ h; simpa [g] using h
    apply (hg.hasSum_iff _).mp
    · apply ((hs z w hz hw).mul_left w).congr_fun
      rintro ⟨j,k⟩; simp [g,shiftCoeff,pow_succ,Function.comp_def]; ring
    · rintro ⟨j,k⟩ h; cases k with
      | zero => simp [shiftCoeff]
      | succ k => exact (h ⟨(j,k),rfl⟩).elim
  · let g (i : Multi) : Multi := (i.1+1,i.2)
    have hg : Function.Injective g := by rintro ⟨j,k⟩ ⟨l,m⟩ h; simpa [g] using h
    apply (hg.hasSum_iff _).mp
    · apply ((hs z w hz hw).mul_left z).congr_fun
      rintro ⟨j,k⟩; simp [g,shiftCoeff,pow_succ,Function.comp_def]; ring
    · rintro ⟨j,k⟩ h; cases j with
      | zero => simp [shiftCoeff]
      | succ j => exact (h ⟨(j,k),rfl⟩).elim

/-- Pairing an actual Banach-valued germ with a fixed Hilbert-space vector
    extracts the pointwise inner products of the coefficient vectors. -/
theorem germ_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {g : ℂ × ℂ → E} {b : ℕ → ℕ → E} (hg : Bidisc.FeatureGerm.HasCoefficients g b) (x : E) :
    HasBidiscCoefficients (fun p => ⟪x,g p⟫_ℂ) (fun j k => ⟪x,b j k⟫_ℂ) := by
  obtain ⟨r,hr,hr1,hs⟩ := hg
  refine ⟨r,hr,hr1,fun z w hz hw => ?_⟩
  apply ((innerSL ℂ x).hasSum (hs z w hz hw)).congr_fun
  rintro ⟨j,k⟩; simp only [innerSL_apply_apply,inner_smul_right]; ring

#print axioms germ_shift
#print axioms germ_inner
end Bidisc.CoeffGram
