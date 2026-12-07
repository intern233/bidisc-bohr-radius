import SCReferenceProduct
import OuterTransfer
open Matrix WithLp
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace BidiscBohr.SC
open SupportLayers
noncomputable section

def refCos : ℂ := (Real.cos referenceAngle:ℝ)
def refSin : ℂ := (Real.sin referenceAngle:ℝ)
def referenceU : Mat := !![refCos,-refSin;refSin,refCos]
def refScale : ℝ := (Real.sqrt 2)⁻¹
def referenceState : State := WithLp.toLp 2 ![-(refScale:ℂ),(refScale:ℂ)*Complex.I]

theorem refTrig_sq : refCos^2+refSin^2=1 := by
  unfold refCos refSin
  exact_mod_cast Real.cos_sq_add_sin_sq referenceAngle

theorem refScale_sq : refScale^2=1/2 := by
  rw [refScale,inv_pow,Real.sq_sqrt (by norm_num)]
  norm_num

@[simp] theorem conj_refCos : conj refCos = refCos := Complex.conj_ofReal _
@[simp] theorem conj_refSin : conj refSin = refSin := Complex.conj_ofReal _

theorem referenceU_unitary : referenceU ∈ unitary Mat := by
  rw [Unitary.mem_iff]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [referenceU,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply] <;>
    first | linear_combination refTrig_sq | ring

theorem referenceU_norm : ‖referenceU‖=1 := CStarRing.norm_of_mem_unitary referenceU_unitary

theorem referenceState_norm : ‖referenceState‖=1 := by
  have h := PiLp.norm_sq_eq_of_L2 _ referenceState
  have hn : 0≤refScale := by unfold refScale; positivity
  have hs : ‖referenceState‖^2 = refScale^2+refScale^2 := by
    refine h.trans ?_
    simp [referenceState,Fin.sum_univ_two,norm_mul,abs_of_nonneg hn]
  nlinarith [norm_nonneg referenceState,refScale_sq]

#print axioms referenceU_unitary
#print axioms referenceState_norm
end
end BidiscBohr.SC
