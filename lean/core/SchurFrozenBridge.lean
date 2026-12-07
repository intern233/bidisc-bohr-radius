import SchurFrozenDefinitions
import SchurPacketTransfer
import SchurMidArithmetic
import SchurUResult
import LinkResidualPositivity
open Matrix Finset Bidisc.CoeffGram BidiscBohr.Certificate
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen BidiscBohr.Certificate.FrozenPhase
noncomputable section
namespace BidiscBohr.SchurCert

def midM (k : Fin 63) : M := scaled (mids k) scaleMid
def frozenB (k : Fin 7) : M := fun i j => (dyadicB k i j:ℂ)/2^50
def frozenM : M := fun i j => (dyadicBase i j:ℂ)/2^50

theorem trueU_scale (k : Fin 63) : trueU k=scaled (rawDiff true (z k)) (radialScale (degree (k.val+3))) := by
  ext i j
  rw [trueU,weighted_entry,scaled_entry]
  simp only [radialScale,denRaw,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_intCast,Complex.ofReal_ofNat,Int.cast_pow,Int.cast_ofNat,div_pow]
  ring

theorem trueP_scale (k : Fin 63) : matrixP true k=scaled (rawP true k) scaleRaw := by
  ext i j
  rw [scaled_entry]
  simp [matrixP,rawP,dyadic,scaleRaw,denRaw,div_eq_mul_inv,mul_comm]

theorem trueQ_scale (k : Fin 63) : matrixQ true k=scaled (rawQ true k) scaleRaw := by
  ext i j
  rw [scaled_entry]
  simp [matrixQ,rawQ,dyadic,scaleRaw,denRaw,div_eq_mul_inv,mul_comm]

theorem mode_enclosure (k : Fin 63) (w : RowPacket)
    (F : ModeFacts (degree (k.val+3)) (rawP true k) (rawQ true k) (rawDiff true (z k)) w)
    (hm : ∀ i j : Fin 66,w.mid i j=mids k i j) (i j : Fin 66) :
    ‖(trueB k-midM k) i j‖ ≤ 1/(2:ℝ)^76 := by
  have e : scaled w.mid scaleMid=midM k := by
    ext i j; rw [midM,scaled_entry,scaled_entry,hm]
  rw [trueB,trueP_scale,trueQ_scale,trueU_scale,← e]
  exact checked_midpoint F i j

theorem base_scale (i j : Fin 66) :
    shiftDual (J true) matrixBase i j=((rawDiff true zBaseNumer i j:ℤ):ℂ)/(baseDen:ℂ) := by
  rw [matrixBase_clears]
  change shiftLin (J true) ((1/13843:ℂ) • dyadic zBaseNumer) i j=_
  rw [map_smul]
  change (1/13843:ℂ)*shiftDual (J true) (dyadic zBaseNumer) i j=_
  rw [shift_dyadic]
  norm_num [baseDen]
  ring

private theorem ratio_close (v z d : ℤ) (hd : 0<d)
    (h : 4*|v*2^50-z*d| ≤ 3*d) :
    ‖(v:ℂ)/(d:ℂ)-(z:ℂ)/2^50‖ ≤ 3/(4*(2:ℝ)^50) := by
  have hp : 0<(d:ℝ) := by exact_mod_cast hd
  have hr : 4*|(v:ℝ)*2^50-(z:ℝ)*(d:ℝ)| ≤ 3*(d:ℝ) := by exact_mod_cast h
  have hx : (v:ℝ)/d-z/2^50=((v:ℝ)*2^50-z*d)/(d*2^50) := by field_simp
  have hc : (v:ℂ)/(d:ℂ)-(z:ℂ)/2^50 = (((v:ℝ)/d-z/2^50:ℝ):ℂ) := by push_cast <;> rfl
  rw [hc,Complex.norm_real,Real.norm_eq_abs,hx,abs_div,abs_of_pos (by positivity : 0<(d:ℝ)*2^50)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hr (by norm_num : (0:ℝ)≤2^50)]

theorem midpoint_B_row (k : Fin 7) (i j : Fin 66) (h : midModeRow k i=true) :
    ‖(midM ⟨k.val,by omega⟩-frozenB k) i j‖≤3/(4*(2:ℝ)^50) := by
  have H := of_decide_eq_true ((allUpTo_spec _ _).mp h j j.isLt)
  have HZ : 4*|mids k i j-(2:ℤ)^26*dyadicB k i j|≤3*2^26 := by
    have hc := (Nat.cast_le (α:=ℤ)).mpr H
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.natCast_natAbs] using hc
  have R : 4*|mids k i j*2^50-dyadicB k i j*(2:ℤ)^76|≤3*2^76 := by
    have e : mids k i j*2^50-dyadicB k i j*(2:ℤ)^76 =
        (mids k i j-2^26*dyadicB k i j)*2^50 := by ring
    rw [e,abs_mul,abs_of_nonneg (by norm_num : (0:ℤ)≤2^50)]
    nlinarith only [mul_le_mul_of_nonneg_right HZ (by norm_num : (0:ℤ)≤2^50)]
  rw [Matrix.sub_apply,midM,scaled_entry]
  simpa only [scaleMid,denMid,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat,Complex.ofReal_one,Complex.ofReal_intCast,
    Int.cast_pow,Int.cast_ofNat,frozenB,div_eq_mul_inv,one_mul,mul_comm] using
    ratio_close (mids k i j) (dyadicB k i j) ((2:ℤ)^76) (by decide) R

theorem midpoint_M_row (i j : Fin 66) (h : midBaseRow i=true) :
    ‖(shiftDual (J true) matrixBase-(∑ k,midM k)-frozenM) i j‖≤3/(4*(2:ℝ)^50) := by
  have H := of_decide_eq_true ((allUpTo_spec _ _).mp h j j.isLt)
  have hd : 0<baseDen*(2:ℤ)^76 := by decide
  have hZ : 4*|freeNumer i j*2^50-dyadicBase i j*(baseDen*2^76)|≤3*(baseDen*2^76) := by
    have hc := (Nat.cast_le (α:=ℤ)).mpr H
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Int.natCast_natAbs,abs_of_pos hd,mul_assoc] using hc
  have sumMid : (∑ k : Fin 63, midM k i j) = (midTotal i j:ℂ)/2^76 := by
    rw [midTotal,isum_eq_range,← Fin.sum_univ_eq_sum_range]
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro k _
    simp [midM,scaled_entry,scaleMid,denMid,div_eq_mul_inv,mul_comm] <;> norm_num
  have diff : shiftDual (J true) matrixBase i j-∑ k : Fin 63,midM k i j =
      (freeNumer i j:ℂ)/((baseDen*(2:ℤ)^76:ℤ):ℂ) := by
    rw [base_scale,sumMid]
    simp only [freeNumer, Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    norm_num [baseDen]
    ring
  rw [Matrix.sub_apply,Matrix.sub_apply,Matrix.sum_apply,diff]
  exact ratio_close _ _ _ hd hZ

theorem frozen_schur_enclosures
    (h : ∀ k : Fin 63,∃ w : RowPacket,
      ModeFacts (degree (k.val+3)) (rawP true k) (rawQ true k) (rawDiff true (z k)) w ∧
      ∀ i j : Fin 66,w.mid i j=mids k i j)
    (ha : ∀ k : Fin 7,∀ i : Fin 66,midModeRow k i=true)
    (hm : ∀ i : Fin 66,midBaseRow i=true) :
    (∀ k : Fin 7,∀ i j, ‖(trueB ⟨k.val,by omega⟩-frozenB k) i j‖<1/(2:ℝ)^50) ∧
    (∀ i j, ‖(trueM-frozenM) i j‖<1/(2:ℝ)^50) := by
  apply phase_enclosures _ _ midM
  · intro k i j; obtain ⟨w,H,K⟩ := h k; exact mode_enclosure k w H K i j
  · exact fun k i j => midpoint_B_row k i j (ha k i)
  · exact fun i j => midpoint_M_row i j (hm i)

#print axioms frozen_schur_enclosures
end BidiscBohr.SchurCert
