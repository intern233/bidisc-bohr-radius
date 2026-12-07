import NormalizedGauge
import AnalyticReflection
noncomputable section
namespace Bidisc.Agler
open ContinuousLinearMap Optim.BohrRadius
open scoped InnerProductSpace ComplexConjugate ComplexOrder

def planeConjugate (A : PlaneEnd) : PlaneEnd := planeTranspose (star A)
theorem planeConjugate_one : planeConjugate 1=1 := by rw [planeConjugate,star_one,planeTranspose_one]
theorem planeConjugate_sub (A B : PlaneEnd) : planeConjugate (A-B)=planeConjugate A-planeConjugate B := by
  rw [planeConjugate,star_sub A B,planeTranspose_sub];rfl
theorem planeConjugate_add (A B : PlaneEnd) : planeConjugate (A+B)=planeConjugate A+planeConjugate B := by
  rw [planeConjugate,star_add A B]; exact planeTransposeL.map_add _ _
theorem planeConjugate_mul (A B : PlaneEnd) : planeConjugate (A*B)=planeConjugate A*planeConjugate B := by
  rw [planeConjugate,star_mul,planeTranspose_mul];rfl
theorem planeConjugate_star (A : PlaneEnd) : planeConjugate (star A)=star (planeConjugate A) :=
  planeTranspose_star (star A)
theorem planeConjugate_norm (A : PlaneEnd) : ‖planeConjugate A‖=‖A‖ := by rw [planeConjugate,planeTranspose_norm];exact norm_star A
theorem planeConjugate_positive (A : PlaneEnd) (h : 0≤A) : 0≤planeConjugate A := by
  rw [planeConjugate,h.star_eq]
  exact (planeTranspose A).nonneg_iff_isPositive.mpr (planeTranspose_positive _ (A.nonneg_iff_isPositive.mp h))
theorem planeConjugate_pencil (p : ℂ × ℂ) : planeConjugate (discPencil p) = discPencil (star p) := by
  rw [planeConjugate,star_eq_adjoint,discPencil,pencil_adjoint,planeTranspose_pencil];rfl
theorem planeConjugate_moment (A : PlaneEnd) (x y : Plane) :
    ⟪conjugatePlane x,planeConjugate A (conjugatePlane y)⟫_ℂ=conj ⟪x,A y⟫_ℂ := by
  rw [planeConjugate,planeTranspose_moment,star_eq_adjoint,adjoint_inner_right,inner_conj_symm]
theorem planeConjugate_trace (A : PlaneEnd) :
    LinearMap.trace ℂ Plane (planeConjugate A).toLinearMap=conj (LinearMap.trace ℂ Plane A.toLinearMap) := by
  rw [LinearMap.trace_eq_sum_inner _ planeBasis,LinearMap.trace_eq_sum_inner _ planeBasis,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : conjugatePlane (planeBasis i)=planeBasis i := by
    fin_cases i
    · change conjugatePlane (planeBasis 0)=planeBasis 0
      rw [planeBasis_zero]; apply (WithLp.equiv 2 _).injective
      exact Prod.ext (map_one _) (map_zero _)
    · change conjugatePlane (planeBasis 1)=planeBasis 1
      rw [planeBasis_one]; apply (WithLp.equiv 2 _).injective
      exact Prod.ext (map_zero _) (map_one _)
  change ⟪planeBasis i,planeConjugate A (planeBasis i)⟫_ℂ=conj ⟪planeBasis i,A (planeBasis i)⟫_ℂ
  simpa only [h] using planeConjugate_moment A (planeBasis i) (planeBasis i)

theorem planeConjugate_smul (r : ℝ) (A : PlaneEnd) : planeConjugate (r • A) = r • planeConjugate A := by
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ) r A,RCLike.real_smul_eq_coe_smul (K:=ℂ) r (planeConjugate A)]
  change planeTranspose (star ((r:ℂ) • A)) = (r:ℂ) • planeTranspose (star A)
  rw [star_smul,show star (r:ℂ)=(r:ℂ) from Complex.conj_ofReal _]
  exact planeTransposeL.map_smul _ _

def reflectionUnit (u : PlaneEndˣ) : PlaneEndˣ where
  val := planeConjugate (u:PlaneEnd)
  inv := planeConjugate (↑u⁻¹:PlaneEnd)
  val_inv := by rw [← planeConjugate_mul,Units.mul_inv,planeConjugate_one]
  inv_val := by rw [← planeConjugate_mul,Units.inv_mul,planeConjugate_one]

def reflectOperator (f : ℂ × ℂ → PlaneEnd) (p : ℂ × ℂ) : PlaneEnd :=
  planeConjugate (f (star p))
def reflectScalar (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ := conj (f (star p))
theorem reflected_analytic {f : ℂ × ℂ → PlaneEnd} (p : ℂ × ℂ) (hf : AnalyticAt ℂ f (star p)) :
    AnalyticAt ℂ (reflectOperator f) p :=
  (planeTransposeL.analyticAt _).comp (f:=fun q => star (f (star q))) (analytic_reflect hf)

theorem reflected_coefficients {H : ℂ × ℂ → ℂ} {a : ℕ → ℕ → ℂ} (h : HasBidiscCoefficients H a) :
    HasBidiscCoefficients (reflectScalar H) (fun j k => conj (a j k)) := by
  obtain ⟨r,hr,h1,hs⟩ := h
  refine ⟨r,hr,h1,?_⟩
  intro z w hz hw
  have eq := (hs (conj z) (conj w) (by simpa using hz) (by simpa using hw)).star
  change HasSum (fun i : ℕ × ℕ => conj (a i.1 i.2)*z^i.1*w^i.2) (conj (H (conj z,conj w)))
  simpa only [Complex.star_def,map_mul,map_pow,Complex.conj_conj] using eq

end Bidisc.Agler
#print axioms Bidisc.Agler.reflected_analytic
#print axioms Bidisc.Agler.reflected_coefficients
