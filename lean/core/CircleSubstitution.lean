import UnitaryGauge
import TransposeModel
import LeftTransfer
noncomputable section
namespace Bidisc.Agler
open ContinuousLinearMap Optim.BohrRadius
open scoped InnerProductSpace ComplexConjugate ComplexOrder

def phaseUnit (a : ℂ) (ha : ‖a‖=1) : ℂˣ := Units.mk0 a (by intro e;simp [e] at ha)
theorem phaseUnit_val (a : ℂ) (ha : ‖a‖=1) : (phaseUnit a ha : ℂ)=a := rfl

def rotateInput (a b : ℂˣ) (p : ℂ × ℂ) : ℂ × ℂ := ((↑a⁻¹:ℂ)*p.1,(↑b⁻¹:ℂ)*p.2)
def rotateCoeff (a b : ℂˣ) (c : ℕ → ℕ → ℂ) (j k : ℕ) : ℂ :=
  c j k * (↑a⁻¹:ℂ)^j * (↑b⁻¹:ℂ)^k
def rotateSupport (a b : ℂˣ) (c : ℕ → ℕ → ℂ) (j k : ℕ) : ℂ :=
  c j k * (a:ℂ)^j * (b:ℂ)^k

theorem rotateInput_norms (a b : ℂˣ) (ha : ‖(a:ℂ)‖=1) (hb : ‖(b:ℂ)‖=1)
    (p : ℂ × ℂ) : ‖(rotateInput a b p).1‖=‖p.1‖ ∧ ‖(rotateInput a b p).2‖=‖p.2‖ := by
  simp [rotateInput,norm_mul,ha,hb]
theorem rotateInput_analytic (a b : ℂˣ) (p : ℂ × ℂ) : AnalyticAt ℂ (rotateInput a b) p :=
  (analyticAt_const.mul analyticAt_fst).prod (analyticAt_const.mul analyticAt_snd)

theorem rotate_coefficients {H : ℂ × ℂ → ℂ} {c : ℕ → ℕ → ℂ} (hh : HasBidiscCoefficients H c)
    (a b : ℂˣ) (ha : ‖(a:ℂ)‖=1) (hb : ‖(b:ℂ)‖=1) :
    HasBidiscCoefficients (fun p => H (rotateInput a b p)) (rotateCoeff a b c) := by
  obtain ⟨r,hr,h1,hs⟩ := hh
  refine ⟨r,hr,h1,?_⟩
  intro z w hz hw
  obtain ⟨nz,nw⟩ := rotateInput_norms a b ha hb (z,w)
  apply (hs _ _ (nz.trans_lt hz) (nw.trans_lt hw)).congr_fun
  intro i
  simp only [rotateInput,rotateCoeff,mul_pow];ring

theorem rotate_coeff_norm (a b : ℂˣ) (ha : ‖(a:ℂ)‖=1) (hb : ‖(b:ℂ)‖=1)
    (c : ℕ → ℕ → ℂ) (j k : ℕ) : ‖rotateCoeff a b c j k‖=‖c j k‖ := by
  simp [rotateCoeff,norm_mul,ha,hb]
theorem rotate_support_norm (a b : ℂˣ) (ha : ‖(a:ℂ)‖=1) (hb : ‖(b:ℂ)‖=1)
    (c : ℕ → ℕ → ℂ) (j k : ℕ) : ‖rotateSupport a b c j k‖=‖c j k‖ := by
  simp [rotateSupport,norm_mul,ha,hb]
theorem rotate_support_product (a b : ℂˣ) (l c : ℕ → ℕ → ℂ) (j k : ℕ) :
    rotateSupport a b l j k*rotateCoeff a b c j k=l j k*c j k := by
  have ha : ((a:ℂ)^j)*((↑a⁻¹:ℂ)^j)=1 := by rw [← mul_pow,Units.mul_inv,one_pow]
  have hb : ((b:ℂ)^k)*((↑b⁻¹:ℂ)^k)=1 := by rw [← mul_pow,Units.mul_inv,one_pow]
  calc
    _ = (l j k*c j k)*(((a:ℂ)^j)*((↑a⁻¹:ℂ)^j))*(((b:ℂ)^k)*((↑b⁻¹:ℂ)^k)) := by unfold rotateSupport rotateCoeff;ring
    _ = _ := by rw [ha,hb,mul_one,mul_one]

theorem pencil_mul (a b c d : ℂ) : (pencil a b:PlaneEnd)*pencil c d=pencil (a*c) (b*d) := by
  ext1 x
  apply (WithLp.equiv 2 _).injective
  exact Prod.ext (mul_assoc _ _ _).symm (mul_assoc _ _ _).symm

theorem planePencil_id : (pencil 1 1:PlaneEnd)=1 := by
  ext1 x
  apply (WithLp.equiv 2 _).injective
  exact Prod.ext (one_mul _) (one_mul _)

def diagonalUnit (a b : ℂˣ) : PlaneEndˣ where
  val := pencil a b
  inv := pencil (↑a⁻¹:ℂ) (↑b⁻¹:ℂ)
  val_inv := by rw [pencil_mul,Units.mul_inv,Units.mul_inv,planePencil_id]
  inv_val := by rw [pencil_mul,Units.inv_mul,Units.inv_mul,planePencil_id]

theorem diagonal_star (a b : ℂˣ) (ha : ‖(a:ℂ)‖=1) (hb : ‖(b:ℂ)‖=1) :
    star (diagonalUnit a b : PlaneEnd)=(↑(diagonalUnit a b)⁻¹:PlaneEnd) := by
  have conj_inv (u : ℂˣ) (hu : ‖(u:ℂ)‖=1) : star (u:ℂ)=(↑u⁻¹:ℂ) := by
    have e : (u:ℂ)*star (u:ℂ)=1 := by
      rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu];norm_num
    have h := congrArg (fun c : ℂ => (↑u⁻¹:ℂ)*c) e
    simpa only [← mul_assoc,Units.inv_mul,one_mul,mul_one] using h
  change (pencil (a:ℂ) (b:ℂ):PlaneEnd).adjoint=pencil (↑a⁻¹:ℂ) (↑b⁻¹:ℂ)
  rw [pencil_adjoint,conj_inv a ha,conj_inv b hb]

theorem diagonal_commute (a b : ℂˣ) (p : ℂ × ℂ) :
    (diagonalUnit a b:PlaneEnd)*discPencil p = discPencil p*(diagonalUnit a b:PlaneEnd) := by
  change (pencil a b:PlaneEnd)*pencil p.1 p.2=pencil p.1 p.2*pencil a b
  rw [pencil_mul,pencil_mul,mul_comm (a:ℂ),mul_comm (b:ℂ)]
end Bidisc.Agler
#print axioms Bidisc.Agler.rotate_coefficients
