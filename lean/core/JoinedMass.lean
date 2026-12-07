import JoinedFeatures
import SingularPinning
noncomputable section
open Optim.BohrRadius Bidisc.Agler
namespace Bidisc.CoeffGram

def predictedDiagonal : ℂ := ⟨3/5,49/100⟩
def predictedOff : ℂ := 1-predictedDiagonal

theorem predictedScalarNorms :
    ‖predictedDiagonal‖^2=(6001/10000:ℝ) ∧ ‖predictedOff‖^2=(4001/10000:ℝ) := by
  constructor <;> rw [Complex.sq_norm,Complex.normSq_apply] <;>
    norm_num [predictedDiagonal,predictedOff]

/-- The reflected phase certificates use conjugates of both complex predictions. -/
def orientedPrediction (flip : Bool) (z : ℂ) : ℂ := if flip then star z else z

theorem orientedScalarNorms (flip : Bool) :
    ‖orientedPrediction flip predictedDiagonal‖^2=(6001/10000:ℝ) ∧
      ‖orientedPrediction flip predictedOff‖^2=(4001/10000:ℝ) := by
  cases flip <;> simpa [orientedPrediction] using predictedScalarNorms

variable {H : Pt → ℂ} {a : Coeff} {K L : Bidisc.Agler.Kernel DiscData}
  [Fact K.PosSemidef] [Fact L.PosSemidef]

/-- The two observed first-jet columns have the exact original channel masses,
because the unused copy vanishes and the original U is isometric. -/
theorem JoinedFeatures.column_norms (J : JoinedFeatures H a K L) :
    ‖WithLp.toLp 2 (J.b 1 0,J.c 1 0)‖=‖J.b 0 0‖ ∧
    ‖WithLp.toLp 2 (J.b 0 1,J.c 0 1)‖=‖J.c 0 0‖ := by
  obtain ⟨_,_,hb₁,hb₂,hc₁,hc₂⟩ := J.first_jet
  have hx := congrArg norm (full_first_column J.U (J.b 0 0) J.unused₁)
  have hy := congrArg norm (full_second_column J.U (J.c 0 0) J.unused₂)
  rw [J.U.norm_map] at hx hy
  change ‖WithLp.toLp 2 (WithLp.toLp 2 (J.b 0 0,(0:RKHS.OfKernel L)), (0:State K L))‖ =
    ‖WithLp.toLp 2 (WithLp.toLp 2 (_,_),(0:State K L))‖ at hx
  change ‖WithLp.toLp 2 (WithLp.toLp 2 ((0:RKHS.OfKernel K),J.c 0 0), (0:State K L))‖ =
    ‖WithLp.toLp 2 (WithLp.toLp 2 (_,_),(0:State K L))‖ at hy
  simp only [WithLp.norm_toLp_fst,WithLp.norm_toLp_snd] at hx hy
  exact ⟨by rw [hb₁,hc₁]; exact hx.symm,by rw [hb₂,hc₂]; exact hy.symm⟩

theorem JoinedFeatures.base_masses (J : JoinedFeatures H a K L) :
    ‖J.b 0 0‖^2+‖J.c 0 0‖^2=1 := by
  rw [J.first_jet.1,J.first_jet.2.1,(J.feature_eq baseNode).1,(J.feature_eq baseNode).2]
  have h : ‖state K L baseNode‖^2=1 := by rw [J.unit_state]; norm_num
  rw [WithLp.prod_norm_sq_eq_of_L2] at h
  exact h

/-- A small Gram-observation residual pins the original state masses. All four
observed columns in this theorem are the actual low coefficients of H's own
analytic feature sequence. -/
theorem JoinedFeatures.mass_pinning (J : JoinedFeatures H a K L) (flip : Bool) {δ : ℝ}
    (hd : δ<404/100000000)
    (hres : ‖J.b 1 0-orientedPrediction flip predictedDiagonal • J.b 0 0‖^2 +
      ‖J.b 0 1-orientedPrediction flip predictedOff • J.b 0 0‖^2 +
      (‖J.c 1 0-orientedPrediction flip predictedOff • J.c 0 0‖^2 + ‖J.c 0 1-orientedPrediction flip predictedDiagonal • J.c 0 0‖^2) ≤ 2300*δ/2) :
    414/1000<‖J.b 0 0‖^2 ∧ ‖J.b 0 0‖^2<586/1000 := by
  let p := ‖J.b 0 0‖^2
  have hm := J.base_masses
  have hc : ‖J.c 0 0‖^2=1-p := by dsimp [p]; linarith
  let x₀ : State K L := WithLp.toLp 2 (J.b 1 0,J.c 1 0)
  let x₁ : State K L := WithLp.toLp 2 (J.b 0 1,J.c 0 1)
  let y₀ : State K L := WithLp.toLp 2 (orientedPrediction flip predictedDiagonal • J.b 0 0,orientedPrediction flip predictedOff • J.c 0 0)
  let y₁ : State K L := WithLp.toLp 2 (orientedPrediction flip predictedOff • J.b 0 0,orientedPrediction flip predictedDiagonal • J.c 0 0)
  apply Bohr135.Bootstrap.column_mass_from_vectors x₀ x₁ y₀ y₁ hd
  · change ‖WithLp.toLp 2 (J.b 1 0,J.c 1 0)‖^2=_
    rw [J.column_norms.1]
  · change ‖WithLp.toLp 2 (J.b 0 1,J.c 0 1)‖^2=_
    rw [J.column_norms.2,hc]
  · rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖orientedPrediction flip predictedDiagonal • J.b 0 0‖^2+‖orientedPrediction flip predictedOff • J.c 0 0‖^2=_
    rw [norm_smul,norm_smul,mul_pow,mul_pow,(orientedScalarNorms flip).1,(orientedScalarNorms flip).2,hc]
    dsimp [p]; ring
  · rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖orientedPrediction flip predictedOff • J.b 0 0‖^2+‖orientedPrediction flip predictedDiagonal • J.c 0 0‖^2=_
    rw [norm_smul,norm_smul,mul_pow,mul_pow,(orientedScalarNorms flip).1,(orientedScalarNorms flip).2,hc]
    dsimp [p]; ring
  · rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
    change ‖J.b 1 0-orientedPrediction flip predictedDiagonal • J.b 0 0‖^2+‖J.c 1 0-orientedPrediction flip predictedOff • J.c 0 0‖^2+
      (‖J.b 0 1-orientedPrediction flip predictedOff • J.b 0 0‖^2+‖J.c 0 1-orientedPrediction flip predictedDiagonal • J.c 0 0‖^2) ≤ _
    linarith only [hres]

#print axioms JoinedFeatures.mass_pinning
end Bidisc.CoeffGram
