import SCOuterFrame
noncomputable section
namespace BidiscBohr.SC
open SupportLayers
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

def angleCos (θ : ℝ) : ℂ := (Real.cos θ:ℝ)
def angleSin (θ : ℝ) : ℂ := (Real.sin θ:ℝ)
def angleU (θ : ℝ) : Mat := !![angleCos θ,-angleSin θ;angleSin θ,angleCos θ]
def angleX (θ : ℝ) (p : ℕ) (m : ℕ × ℕ) : ℂ :=
  let c := Real.cos θ
  let s := Real.sin θ
  if p=0 then
    if m=(1,0) then -1 else if m=(1,1) then ⟨c,-s⟩ else 0
  else if m=(0,1) then -Complex.I else if m=(1,1) then ⟨s,c⟩ else 0
def angleY (θ : ℝ) (q : ℕ) (m : ℕ × ℕ) : ℂ :=
  let c := Real.cos θ
  let s := Real.sin θ
  if q=0 then
    if m=(0,0) then ⟨-c,-s⟩ else if m=(0,1) then 1 else 0
  else if m=(0,0) then ⟨-s,c⟩ else if m=(1,0) then -Complex.I else 0
def angleSquare (θ : ℝ) (j k : ℕ) : ℝ :=
  ((rectIndices j k).map (fun v =>
    reciprocalCoeff (Real.cos θ) v.1 v.2 * reciprocalCoeff (Real.cos θ) (j-v.1) (k-v.2))).sum
def angleLag (θ : ℝ) (j k a b : ℕ) : ℂ := if a≤j ∧ b≤k then (angleSquare θ (j-a) (k-b):ℂ) else 0
def angleProduct (θ : ℝ) (j k p q : ℕ) : ℂ :=
  (1/2:ℂ)*(((xPositions p).flatMap (fun x => (yPositions q).map (fun y =>
    angleX θ p x*angleY θ q y*angleLag θ j k (x.1+y.1) (x.2+y.2)))).sum)
theorem angleU_reference : angleU referenceAngle=referenceU := rfl
theorem angle_product_reference : angleProduct referenceAngle=referenceProduct := rfl
theorem angle_square_reference : angleSquare referenceAngle=referenceSquare := rfl
theorem angle_trig_sq (θ : ℝ) : (angleCos θ)^2+(angleSin θ)^2=1 := by
  unfold angleCos angleSin
  exact_mod_cast Real.cos_sq_add_sin_sq θ
@[simp] theorem conj_angleCos (θ : ℝ) : conj (angleCos θ) = angleCos θ := Complex.conj_ofReal _
@[simp] theorem conj_angleSin (θ : ℝ) : conj (angleSin θ) = angleSin θ := Complex.conj_ofReal _
theorem angleU_unitary (θ : ℝ) : angleU θ ∈ unitary Mat := by
  rw [Unitary.mem_iff]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [angleU,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply] <;>
    first | linear_combination angle_trig_sq θ | ring
theorem angleU_norm (θ : ℝ) : ‖angleU θ‖=1 := CStarRing.norm_of_mem_unitary (angleU_unitary θ)
end BidiscBohr.SC
#print axioms BidiscBohr.SC.angle_product_reference
