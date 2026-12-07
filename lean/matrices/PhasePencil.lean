import PhaseArcCertificate

open scoped Matrix MatrixOrder ComplexOrder
namespace BidiscBohr.Certificate

/-- The actual real-linear phase dependence in every source vertex test. -/
noncomputable def phasePencil {ι : Type*} (U : Matrix ι ι ℂ) : ℂ →ₗ[ℝ] Matrix ι ι ℂ where
  toFun z := z • U + star z • U.conjTranspose
  map_add' x y := by simp only [star_add,add_smul]; abel
  map_smul' r z := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Complex.star_def,
      map_mul, Complex.conj_ofReal, RingHom.id_apply, smul_eq_mul]
    ring

theorem phase_arc_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D U : Matrix ι ι ℂ) {a b t : ℝ} (ha : 0 ≤ a) (hab : a < b) (ht : a ≤ t) (ht' : t ≤ b)
    (h : ∀ u ∈ ({phasePoint a,tangentVertex a b,phasePoint b} : Set ℂ),
      (D + (u • U + star u • U.conjTranspose)).PosSemidef) :
    (D + (phasePoint t • U + star (phasePoint t) • U.conjTranspose)).PosSemidef :=
  phase_triangle D (phasePencil U) (phasePoint_between ha hab ht ht')
    (h _ (by simp)) (h _ (by simp)) (h _ (by simp))

end BidiscBohr.Certificate
