import LeftGauge
import PolarComparison
noncomputable section
namespace Bidisc.Agler
open ContinuousLinearMap
open scoped InnerProductSpace ComplexOrder

def changeOperator (K : PlaneEndˣ) (A : PlaneEnd) : PlaneEnd :=
  (↑K⁻¹:PlaneEnd)*A*(K:PlaneEnd)
theorem changeOperator_mul (K : PlaneEndˣ) (A B : PlaneEnd) :
    changeOperator K (A*B)=changeOperator K A*changeOperator K B := by simp [changeOperator,mul_assoc]
theorem changeOperator_subone (K : PlaneEndˣ) (A : PlaneEnd) :
    changeOperator K (1-A)=1-changeOperator K A := by simp [changeOperator,sub_mul,mul_sub,mul_assoc]
theorem changeOperator_inverse (K : PlaneEndˣ) (A : PlaneEnd) :
    changeOperator K (Ring.inverse A)=Ring.inverse (changeOperator K A) := by
  unfold changeOperator
  rw [Ring.inverse_mul (Or.inr K.isUnit),Ring.inverse_mul (Or.inl (K⁻¹).isUnit),
    Ring.inverse_unit,Ring.inverse_unit,inv_inv,mul_assoc]
theorem changeOperator_trace (K : PlaneEndˣ) (A : PlaneEnd) :
    LinearMap.trace ℂ Plane (changeOperator K A).toLinearMap=LinearMap.trace ℂ Plane A.toLinearMap := by
  change LinearMap.trace ℂ Plane (((↑K⁻¹:PlaneEnd).toLinearMap*A.toLinearMap)*(K:PlaneEnd).toLinearMap)=_
  rw [LinearMap.trace_mul_comm]
  change LinearMap.trace ℂ Plane (((K:PlaneEnd)*((↑K⁻¹:PlaneEnd)*A)).toLinearMap)=_
  simp
theorem changeOperator_smul (K : PlaneEndˣ) (r : ℝ) (A : PlaneEnd) :
    changeOperator K (r • A)=r • changeOperator K A := by
  ext1 x
  change (↑K⁻¹:PlaneEnd) (r • A ((K:PlaneEnd) x)) = r • (↑K⁻¹:PlaneEnd) (A ((K:PlaneEnd) x))
  exact ((↑K⁻¹:PlaneEnd).restrictScalars ℝ).map_smul r _

def transformedW (a b k : ℂˣ) (W : ℂ × ℂ → PlaneEnd) (p : ℂ × ℂ) : PlaneEnd :=
  let K := diagonalUnit 1 k
  let L := K*diagonalUnit a b
  (↑L⁻¹:PlaneEnd)*W (rotateInput a b p)*(K:PlaneEnd)
def transformedQ (a b k : ℂˣ) (Q : PlaneEndˣ) : PlaneEndˣ :=
  let K := diagonalUnit 1 k
  let L := K*diagonalUnit a b
  L⁻¹*Q*K

theorem rotated_pencil (a b k : ℂˣ) (p : ℂ × ℂ) :
    let K := diagonalUnit 1 k
    let L := K*diagonalUnit a b
    discPencil (rotateInput a b p)*(L:PlaneEnd)=(K:PlaneEnd)*discPencil p := by
  dsimp only [Units.val_mul]
  change (pencil ((↑a⁻¹:ℂ)*p.1) ((↑b⁻¹:ℂ)*p.2):PlaneEnd)*(pencil 1 k*pencil a b)=pencil 1 k*pencil p.1 p.2
  rw [pencil_mul,pencil_mul,pencil_mul]
  congr 1
  · simp [mul_comm,mul_left_comm,mul_assoc]
  · calc (↑b⁻¹:ℂ)*p.2*((k:ℂ)*(b:ℂ)) = (k:ℂ)*p.2*((↑b⁻¹:ℂ)*(b:ℂ)) := by ring
         _ = _ := by simp

theorem transformed_constant_rotation (a b k : ℂˣ) (Q : PlaneEndˣ) (R : PlaneEnd)
    (h : (Q:PlaneEnd)*(diagonalUnit 1 k:PlaneEnd) =
      (diagonalUnit 1 k:PlaneEnd)*(diagonalUnit a b:PlaneEnd)*R) :
    (transformedQ a b k Q:PlaneEnd) = R := by
  let K := diagonalUnit 1 k
  let L := K*diagonalUnit a b
  change (↑L⁻¹:PlaneEnd)*(Q:PlaneEnd)*(K:PlaneEnd)=_
  rw [mul_assoc,h]
  change (↑L⁻¹:PlaneEnd)*((L:PlaneEnd)*R)=R
  simp

/-- The same analytic defect is transported pointwise by a fixed unitary
similarity and the same two input rotations; no new existential factor is chosen. -/
theorem transformed_F (a b k : ℂˣ) (Q : PlaneEndˣ) (W : ℂ × ℂ → PlaneEnd) (p : ℂ × ℂ) :
    let K := diagonalUnit 1 k
    let L := K*diagonalUnit a b
    comparisonF (transformedQ a b k Q) (transformedW a b k W) p =
      changeOperator L (comparisonF Q W (rotateInput a b p)) := by
  let K := diagonalUnit 1 k
  let L := K*diagonalUnit a b
  let q := rotateInput a b p
  let Z := discPencil p
  let Z' := discPencil q
  have zp : Z'*(L:PlaneEnd)=(K:PlaneEnd)*Z := rotated_pencil a b k p
  let X := W q*(↑Q⁻¹:PlaneEnd)
  let Y := (Q:PlaneEnd)*Z'
  let u := transformedQ a b k Q
  have xx : transformedW a b k W p*(↑u⁻¹:PlaneEnd)=changeOperator L X := by
    change ((↑L⁻¹:PlaneEnd)*W q*(K:PlaneEnd))*(↑(L⁻¹*Q*K)⁻¹:PlaneEnd)=(↑L⁻¹:PlaneEnd)*(W q*(↑Q⁻¹:PlaneEnd))*(L:PlaneEnd)
    simp [mul_assoc]
  have yy : (u:PlaneEnd)*Z=changeOperator L Y := by
    change (↑L⁻¹:PlaneEnd)*(Q:PlaneEnd)*(K:PlaneEnd)*Z=(↑L⁻¹:PlaneEnd)*((Q:PlaneEnd)*Z')*(L:PlaneEnd)
    simp only [mul_assoc];rw [zp]
  change (1/2:ℝ) • ((1-transformedW a b k W p*(↑u⁻¹:PlaneEnd))*
      Ring.inverse (1-((u:PlaneEnd)*Z)*(transformedW a b k W p*(↑u⁻¹:PlaneEnd)))*(1-(u:PlaneEnd)*Z)) =
    changeOperator L ((1/2:ℝ) • ((1-X)*Ring.inverse (1-Y*X)*(1-Y)))
  rw [xx,yy,changeOperator_smul]
  simp only [changeOperator_mul,changeOperator_subone,changeOperator_inverse]

theorem transformed_trace_zero (a b k : ℂˣ) (Q : PlaneEndˣ) (W : ℂ × ℂ → PlaneEnd) :
    LinearMap.trace ℂ Plane (comparisonF (transformedQ a b k Q) (transformedW a b k W) 0).toLinearMap =
      LinearMap.trace ℂ Plane (comparisonF Q W 0).toLinearMap := by
  rw [transformed_F,changeOperator_trace];simp [rotateInput];rfl

end Bidisc.Agler
#print axioms Bidisc.Agler.transformed_F
#print axioms Bidisc.Agler.transformed_trace_zero
