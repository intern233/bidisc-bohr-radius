import ArcPhaseBindings
import SubmittedPhasePencil
open scoped MatrixOrder ComplexOrder BigOperators
namespace BidiscBohr.Certificate.FrozenPhase
open KernelMatrix
noncomputable section

def rationalEntry (cut : Nat) (t : RTerm) (i j : Nat) : ℂ :=
  ((t.2.2 : ℂ)/(2:ℂ)^50) * (if t.2.1 then Complex.I else 1) *
    ((basisEntry t.1 (i+cut) (j+cut):ℤ):ℂ)
def rationalMatrix (cut : Nat) (ts : List RTerm) : Matrix (Fin (66-cut)) (Fin (66-cut)) ℂ :=
  fun i j => (ts.map fun t => rationalEntry cut t i j).sum

theorem normalized_recipe_entry (cut d : Nat) (hd : d≠0) (ts : List Term) (i j : Nat) :
    (((ts.map fun t => if t.imag=false then t.weight*basisEntry t.basis (i+cut) (j+cut) else 0).sum:ℤ):ℂ) +
       Complex.I*(((ts.map fun t => if t.imag=true then t.weight*basisEntry t.basis (i+cut) (j+cut) else 0).sum:ℤ):ℂ) =
    (d:ℂ)*((readTerms ts d).map fun t => rationalEntry cut t i j).sum := by
  have hdc : (d:ℂ)≠0 := by exact_mod_cast hd
  induction ts with
  | nil => simp [readTerms]
  | cons t ts ih =>
    rcases t with ⟨b,im,w⟩
    simp only [readTerms] at ih
    simp only [List.map_cons,List.sum_cons,Int.cast_add,readTerms,mul_add]
    cases im
    · simp only [Bool.false_eq_true,if_true,if_false,Int.cast_zero,zero_add,mul_add]
      have h1 : ((w*basisEntry b (i+cut) (j+cut):ℤ):ℂ) =
          (d:ℂ)*rationalEntry cut (b,false,(w:Rat)*((2^50:Nat):Rat)/(d:Rat)) i j := by
        simp only [rationalEntry,Bool.false_eq_true,if_false,mul_one,
          Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast]
        push_cast; field_simp [hdc]; norm_num
      linear_combination h1 + ih
    · simp only [Bool.true_eq_false,if_true,if_false,Int.cast_zero,zero_add,mul_add]
      have h1 : Complex.I*((w*basisEntry b (i+cut) (j+cut):ℤ):ℂ) =
          (d:ℂ)*rationalEntry cut (b,true,(w:Rat)*((2^50:Nat):Rat)/(d:Rat)) i j := by
        simp only [rationalEntry,if_true,
          Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast]
        push_cast; field_simp [hdc]; norm_num
      linear_combination h1 + ih

theorem normalization_of_original (r : Recipe) (hd : r.den≠0) :
    ((r.den:ℝ)⁻¹) • submittedPencil r=rationalMatrix r.cut (readTerms r.terms r.den) := by
  apply Matrix.ext
  intro i j
  have h := normalized_recipe_entry r.cut r.den hd r.terms i j
  change ((r.den:ℝ)⁻¹) • (((componentEntry r false i j:ℤ):ℂ)+
      Complex.I*((componentEntry r true i j:ℤ):ℂ))=_
  simp only [componentEntry] at *
  rw [h,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hd),one_mul]
  rfl

theorem rational_recipe_pos (r : Recipe) (hd : 0<r.den) (h : (submittedPencil r).PosSemidef) :
    (rationalMatrix r.cut (readTerms r.terms r.den)).PosSemidef := by
  rw [←normalization_of_original r (by omega)]
  exact h.smul (inv_nonneg.mpr (by positivity))
end
end BidiscBohr.Certificate.FrozenPhase
