import SchurPacketSound
import SchurPhaseAssembly
open Matrix Finset
open scoped Matrix.Norms.Operator
noncomputable section
namespace BidiscBohr.SchurCert

def zMatrix (a : Tbl) : M := fun i j => (a i j : ℂ)
def scaled (a : Tbl) (r : ℝ) : M := r • zMatrix a

theorem lift_mm (a b : Tbl) : zMatrix (mm a b)=zMatrix a*zMatrix b := by
  ext i j
  simp only [zMatrix,mm,Matrix.mul_apply,Int.cast_sum,Int.cast_mul]
  exact (Fin.sum_univ_eq_sum_range (fun k => (a i k:ℂ)*(b k j:ℂ)) 66).symm

theorem scaled_mul (a b : Tbl) (r s : ℝ) : scaled a r*scaled b s=scaled (mm a b) (r*s) := by
  simp only [scaled,lift_mm,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm r s]

theorem scaled_adj (a : Tbl) (r : ℝ) : (scaled a r).conjTranspose=scaled (trn a) r := by
  ext i j; simp [scaled,zMatrix,trn,Matrix.conjTranspose_apply,Complex.real_smul]

theorem scaled_entry (a : Tbl) (r : ℝ) (i j : Fin 66) :
    scaled a r i j=((r*(a i j:ℝ):ℝ):ℂ) := by simp [scaled,zMatrix,Complex.real_smul]

def radialScale (d : Nat) : ℝ := (4192:ℝ)^d/((13843:ℝ)^d*(denRaw:ℝ))
def scaleRaw : ℝ := 1/(denRaw:ℝ)
def scaleInv : ℝ := 1/(denInv:ℝ)
def scaleMid : ℝ := 1/(denMid:ℝ)

theorem bounds_transport {d : ℕ} {a b c : Tbl} {w : RowPacket} (F : ModeFacts d a b c w) :
    (∀ i j : Fin 66, ‖scaled w.xp scaleInv i j‖≤(2:ℝ)^45) ∧
    (∀ i j : Fin 66, ‖scaled w.xq scaleInv i j‖≤(2:ℝ)^45) ∧
    (∀ i j : Fin 66, ‖(1-scaled a scaleRaw*scaled w.xp scaleInv) i j‖≤1/(2:ℝ)^176) ∧
    (∀ i j : Fin 66, ‖(1-scaled b scaleRaw*scaled w.xq scaleInv) i j‖≤1/(2:ℝ)^176) ∧
    (∀ i j : Fin 66, ‖scaled c (radialScale d) i j‖≤4) := by
  have hx (t : Tbl) (H : bounded t (2^229)) (i j : Fin 66) : ‖scaled t scaleInv i j‖≤(2:ℝ)^45 := by
    rw [scaled_entry,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    have h : |(t i j:ℝ)|≤(2:ℝ)^229 := by exact_mod_cast H i i.isLt j j.isLt
    norm_num [scaleInv,denInv]
    linarith only [h]
  have hh (A X R : Tbl) (HB : bounded R (2^56)) (HE : ∀ i<66, ∀ j<66, mm A X i j=eyeAt i j+R i j)
      (i j : Fin 66) : ‖(1-scaled A scaleRaw*scaled X scaleInv) i j‖≤1/(2:ℝ)^176 := by
    have h : |(R i j:ℝ)|≤(2:ℝ)^56 := by exact_mod_cast HB i i.isLt j j.isLt
    have he' : (1-scaled A scaleRaw*scaled X scaleInv) i j =
        ((-scaleRaw*scaleInv*(R i j:ℝ):ℝ):ℂ) := by
      rw [scaled_mul,Matrix.sub_apply,scaled_entry,HE i i.isLt j j.isLt]
      by_cases h : i=j
      · subst j; simp [eyeAt,scaleRaw,scaleInv,denRaw,denInv,Matrix.one_apply]
        <;> ring
      · have h' : i.val≠j.val := fun e => h (Fin.ext e)
        simp [eyeAt,h',h] <;> ring
    rw [he',Complex.norm_real,Real.norm_eq_abs,abs_mul]
    norm_num [scaleRaw,denRaw,scaleInv,denInv]
    linarith only [h]
  refine ⟨hx _ F.xp,hx _ F.xq,hh _ _ _ F.rp F.solveP,hh _ _ _ F.rq F.solveQ,?_⟩
  intro i j
  rw [scaled_entry,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  have h : |(c i j:ℝ)|≤(2:ℝ)^50 := by exact_mod_cast F.cBound i i.isLt j j.isLt
  have hscale : |radialScale d|≤1/(2:ℝ)^48 := by
    have hp : (4192:ℝ)^d≤(13843:ℝ)^d := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    rw [abs_of_nonneg (by dsimp [radialScale,denRaw]; positivity)]
    dsimp [radialScale,denRaw]
    push_cast
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hp (by norm_num : (0:ℝ)≤2^48)]
  exact (mul_le_mul hscale h (abs_nonneg _) (by positivity)).trans (by norm_num)

theorem approx_as_integer {d : ℕ} {a b c : Tbl} {w : RowPacket} (F : ModeFacts d a b c w) (i j : Fin 66) :
    approxBase (scaled a scaleRaw) (scaled b scaleRaw) (scaled c (radialScale d))
      (scaled w.xp scaleInv) (scaled w.xq scaleInv) i j =
      (((numApprox d a b w i j:ℝ)/(denApprox d:ℝ):ℝ):ℂ) := by
  rw [approxBase,scaled_adj,mul_assoc,mul_assoc,scaled_mul,scaled_mul,scaled_mul,scaled_mul]
  simp only [Matrix.smul_apply,Matrix.add_apply,scaled_entry,Complex.real_smul]
  rw [numApprox,F.quad i i.isLt j j.isLt,denApprox]
  dsimp [radialScale,scaleInv,scaleRaw,denInv,denRaw]
  push_cast
  rw [show 2*d=d+d by omega]
  simp only [pow_add]
  field_simp
  <;> ring

theorem midpoint_transport {d : ℕ} {a b c : Tbl} {w : RowPacket} (F : ModeFacts d a b c w) (i j : Fin 66) :
    ‖(approxBase (scaled a scaleRaw) (scaled b scaleRaw) (scaled c (radialScale d))
      (scaled w.xp scaleInv) (scaled w.xq scaleInv)-scaled w.mid scaleMid) i j‖≤1/(2:ℝ)^77 := by
  rw [Matrix.sub_apply,approx_as_integer F,scaled_entry,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hd : 0<(denApprox d:ℝ) := by dsimp [denApprox,denInv,denRaw]; positivity
  have h := F.rounding i i.isLt j j.isLt
  have hr : (2:ℝ)*|(denApprox d:ℝ)*(w.mid i j:ℝ) - (numApprox d a b w i j:ℝ)*denMid| ≤ denApprox d := by exact_mod_cast h
  have he : (numApprox d a b w i j:ℝ)/(denApprox d:ℝ)-scaleMid*(w.mid i j:ℝ) =
      -((denApprox d:ℝ)*(w.mid i j:ℝ)-(numApprox d a b w i j:ℝ)*denMid)/((denApprox d:ℝ)*denMid) := by
    dsimp [scaleMid,denMid]; field_simp [hd.ne']; ring
  rw [he,abs_div,abs_neg,abs_of_pos (by dsimp [denMid]; positivity : 0<(denApprox d:ℝ)*(denMid:ℝ))]
  apply (div_le_div_iff₀ (by dsimp [denMid]; positivity) (by positivity)).mpr
  norm_num [denMid] at hr ⊢
  linarith only [hr]

theorem checked_midpoint {d : ℕ} {a b c : Tbl} {w : RowPacket} (F : ModeFacts d a b c w) (i j : Fin 66) :
    ‖(trueBase (scaled a scaleRaw) (scaled b scaleRaw) (scaled c (radialScale d))-
      scaled w.mid scaleMid) i j‖≤1/(2:ℝ)^76 := by
  obtain ⟨H₁,H₂,H₃,H₄,H₅⟩ := bounds_transport F
  exact mid_error _ _ _ _ _ _ H₁ H₂ H₃ H₄ H₅ (midpoint_transport F) i j

#print axioms checked_midpoint
end BidiscBohr.SchurCert
