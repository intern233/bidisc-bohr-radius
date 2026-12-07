import SCTorusJoin
import TorusAllCharts
open Matrix
open scoped ComplexOrder ComplexConjugate
namespace BidiscBohr.SC
open TorusCertificate
noncomputable section

def realHerm (a b c d : ℝ) : M :=
 !![(a:ℂ),(c:ℂ)+(d:ℂ)*Complex.I;(c:ℂ)-(d:ℂ)*Complex.I,(b:ℂ)]

theorem realHerm_psd {a b c d : ℝ} (ha : 0<a) (he : 0≤a*b-(c^2+d^2)) :
    (realHerm a b c d).PosSemidef := by
  let z : ℂ := (c:ℂ)+(d:ℂ)*Complex.I
  let e := a*b-(c^2+d^2)
  let v : Fin 2 → ℂ := ![(a:ℂ),conj z]
  let diag : Fin 2 → ℂ := ![0,(e:ℂ)]
  have hp := (Matrix.posSemidef_vecMulVec_self_star v).add (Matrix.PosSemidef.diagonal (d:=diag) (by
    intro i; fin_cases i; exact le_rfl; exact Complex.zero_le_real.mpr he))
  have hmat : a • realHerm a b c d = Matrix.vecMulVec v (star v)+Matrix.diagonal diag := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [realHerm,v,diag,Matrix.vecMulVec,Matrix.diagonal,Complex.real_smul,z,e,
        Complex.ext_iff,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
        Complex.sub_re,Complex.sub_im,sq] <;> try constructor <;> try simp [Complex.mul_re,Complex.mul_im] <;> ring
    all_goals ring
  have hs := hp.smul (inv_pos.mpr ha).le
  rwa [← hmat,smul_smul,inv_mul_cancel₀ ha.ne',one_smul] at hs

def channelMatrix (u : Fin 4 → ℝ) : M := realHerm (u 0) (u 1) (u 2) (u 3)

theorem matrix_discrepancy_psd {u v : Fin 4 → ℝ} {e δ : ℝ} (he : 0<e) (hd : 3*e≤δ)
    (h : ∀ i, |u i-v i|≤e) :
    ((channelMatrix u - channelMatrix v) + δ • (1:M)).PosSemidef := by
  set a := u 0-v 0
  set b := u 1-v 1
  set c := u 2-v 2
  set d := u 3-v 3
  have ha : -e ≤ a := (abs_le.mp (h 0)).1
  have hb : -e ≤ b := (abs_le.mp (h 1)).1
  have hc : c^2 ≤ e^2 := sq_le_sq.mpr (by simpa [abs_of_pos he] using h 2)
  have hf : d^2 ≤ e^2 := sq_le_sq.mpr (by simpa [abs_of_pos he] using h 3)
  have h1 : 2*e≤a+δ := by linarith
  have h2 : 2*e≤b+δ := by linarith
  have hprod := mul_le_mul h1 h2 (by linarith : 0≤2*e) (by linarith : 0≤a+δ)
  have hp := realHerm_psd (a:=a+δ) (b:=b+δ) (c:=c) (d:=d) (by linarith) (by nlinarith)
  convert hp using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [channelMatrix,realHerm,a,b,c,d,Complex.real_smul,Matrix.one_apply] <;> ring

def coeffBudget : ℝ := 16991855/10^12
def physicalRounded (z w : ℂ) (ch : Fin 4) : ℝ := scalarSymbol ch z w/(2*G)

theorem physicalRounded_psd (z w : ℂ) (hz : ‖z‖=1) (hw : ‖w‖=1) :
    (channelMatrix (physicalRounded z w)).PosSemidef := by
  have hs := (rounded_symbol_psd z w hz hw).smul (show 0≤ (2*(G:ℝ))⁻¹ by norm_num [G])
  convert hs using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [channelMatrix,realHerm,physicalRounded,symbol,Complex.real_smul] <;> ring

theorem true_shifted_psd (r : ℝ) (z w : ℂ)
    (hr : (L:ℝ)/(K:ℝ)≤r ∧ r≤(U:ℝ)/(K:ℝ)) (hz : ‖z‖=1) (hw : ‖w‖=1) :
    (channelMatrix (fun i => trueShifted rawProduct r i z w) + (81/1000000:ℝ) • (1:M)).PosSemidef := by
  have h := matrix_discrepancy_psd (u:=fun i => trueShifted rawProduct r i z w)
    (v:=physicalRounded z w) (e:=coeffBudget) (δ:=81/1000000)
    (by norm_num [coeffBudget]) (by norm_num [coeffBudget]) (fun i => true_torus_error r i z w hr hz hw)
  simpa only [sub_add_eq_add_sub,add_sub_cancel_right] using h.add (physicalRounded_psd z w hz hw)

#print axioms true_shifted_psd
end
end BidiscBohr.SC
