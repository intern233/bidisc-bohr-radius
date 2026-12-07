import FrozenDegreeTen
import RawBorderFinal
import UpwardShift

open Matrix Finset
open scoped BigOperators ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.Frozen
open Bidisc.CoeffGram

/-- Check the raw successor tables against the independently constructed
total-degree triangle and the actual matrix J. -/
theorem frozen_indices : (∀ b : Bool, ∀ i : Fin 66, (successorIndex b i).map Fin.val =
    if up b i<66 then some (up b i) else none) ∧
    (∀ i : Fin 66, degree i=(monomial i).1+(monomial i).2) := by
  set_option maxRecDepth 200000 in
  set_option maxHeartbeats 0 in decide +kernel

theorem dyadic_mode_border (k : Fin 63) :
    borderMode (modeUnweighted k) k = modeUnweighted k := by
  ext i j
  have hr := (original_border k.isLt j.isLt).1
  have hc := (original_border k.isLt i.isLt).2
  by_cases hi : i=0
  · subst i; simp [borderMode,modeUnweighted,dyadic,hr]
  · by_cases hj : j=0
    · subst j
      by_cases he : i=hotIndex k
      · have he' : i.val=k.val+3 := congrArg Fin.val he
        have hz : z k i 0 = 140737488355328 := by simpa only [he',if_pos] using hc
        simp only [borderMode,if_neg hi,if_pos rfl,if_pos he,modeUnweighted,dyadic]
        change (1:ℂ)/2 = ((z k i 0 : ℤ):ℂ)/281474976710656
        rw [hz]
        norm_num
      · have he' : i.val≠k.val+3 := fun e => he (Fin.ext e)
        simp [borderMode,hi,he,modeUnweighted,dyadic,hc,he']
    · simp [borderMode,hi,hj]


theorem up_some {b : Bool} {i v : Fin 66} (h : successorIndex b i=some v) :
    up b i=v.val ∧ up b i<66 := by
  have e := frozen_indices.1 b i
  rw [h] at e
  by_cases hh : up b i<66
  · simp [hh] at e; exact ⟨e.symm,hh⟩
  · simp [hh] at e

theorem up_none {b : Bool} {i : Fin 66} (h : successorIndex b i=none) :
    ¬up b i<66 := by
  have e := frozen_indices.1 b i
  rw [h] at e
  intro hh
  simp [hh] at e

theorem shift_dyadic (b : Bool) (f : Nat → Nat → Int) (i j : Fin 66) :
    shiftDual (J b) (dyadic f) i j = (rawDiff b f i j : ℂ)/281474976710656 := by
  rw [shiftDual_successor]
  cases hi : successorIndex b i with
  | none => cases hj : successorIndex b j <;>
      simp [dyadic,rawDiff,up_none hi,neg_div]
  | some x =>
    cases hj : successorIndex b j with
    | none => simp [dyadic,rawDiff,up_none hj,neg_div]
    | some y =>
      obtain ⟨he,hv⟩ := up_some hi
      obtain ⟨he',hv'⟩ := up_some hj
      simp [dyadic,rawDiff,hv,hv',he,he',sub_div]

def pairSlot : Fin 66 ⊕ Fin 66 → Nat
  | .inl x => x.val
  | .inr x => 66+x.val

noncomputable def scaledCube (b : Bool) (k : Fin 63) :
    Matrix (Fin 66 ⊕ Fin 66) (Fin 66 ⊕ Fin 66) ℂ :=
  fun i j => (cubeNumer b k (pairSlot i) (pairSlot j):ℂ)/(cubeDen k:ℂ)

theorem block_scale (x : ℤ) (d : ℕ) : (x:ℂ)/281474976710656 =
    ((13843:ℤ)^d*x:ℤ)/(281474976710656*13843^d:ℂ) := by
  push_cast
  field_simp

theorem cross_scale (x : ℤ) (d : ℕ) : (4192/13843:ℂ)^d*((x:ℂ)/281474976710656) =
    ((4192:ℤ)^d*x:ℤ)/(281474976710656*13843^d:ℂ) := by
  push_cast
  rw [div_pow]
  field_simp

theorem weighted_entry (b : Bool) (k : Fin 63) (i j : Fin 66) :
    shiftDual (J b) (matrixMode k) i j =
    (4192/13843:ℂ)^(degree (k.val+3)) * ((rawDiff b (z k) i j:ℂ)/281474976710656) := by
  have he := frozen_indices.2 (hotIndex k)
  change degree (k.val+3) = _ at he
  change shiftLin (J b) ((packetRad (hotIndex k):ℂ) • borderMode (modeUnweighted k) k) i j = _
  rw [dyadic_mode_border,map_smul]
  change (packetRad (hotIndex k):ℂ) * shiftDual (J b) (dyadic (z k)) i j = _
  rw [shift_dyadic,he]
  simp [packetRad]

theorem originalCube_scaled (b : Bool) (k : Fin 63) : originalCube b k = scaledCube b k := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · simp only [originalCube,Matrix.fromBlocks_apply₁₁,scaledCube,pairSlot,cubeNumer,i.isLt,
      j.isLt,if_true,cubeDen,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact block_scale _ _
  · simp only [originalCube,Matrix.fromBlocks_apply₁₂,scaledCube,pairSlot,cubeNumer,i.isLt,
      if_true,show ¬66+j.val<66 by omega,if_false,Nat.add_sub_cancel_left,cubeDen,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,weighted_entry]
    exact cross_scale _ _
  · simp only [originalCube,Matrix.fromBlocks_apply₂₁,scaledCube,pairSlot,cubeNumer,
      show ¬66+i.val<66 by omega,if_false,j.isLt,if_true,Nat.add_sub_cancel_left,
      cubeDen,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Matrix.conjTranspose_apply,weighted_entry]
    simp only [Complex.star_def, map_mul, map_div₀, map_pow, map_ofNat, map_intCast]
    exact cross_scale _ _
  · simp only [originalCube,Matrix.fromBlocks_apply₂₂,scaledCube,pairSlot,cubeNumer,
      show ¬66+i.val<66 by omega,show ¬66+j.val<66 by omega,if_false,Nat.add_sub_cancel_left,
      cubeDen,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact block_scale _ _

end BidiscBohr.Certificate.Frozen
