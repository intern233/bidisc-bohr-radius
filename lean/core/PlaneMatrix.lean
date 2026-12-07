import PlaneAxes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
noncomputable section
namespace Bidisc.Agler
/-- The matrix entries are listed in the usual order, by rows. -/
def planeMatrix (a b c d : ℂ) : Plane →L[ℂ] Plane := LinearMap.toContinuousLinearMap
  { toFun := fun x : Plane => WithLp.toLp 2 (a*x.fst+b*x.snd,c*x.fst+d*x.snd)
    map_add' := by
      intro x y
      apply (WithLp.equiv 2 _).injective
      apply Prod.ext
      · change a*(x.fst+y.fst)+b*(x.snd+y.snd) = (a*x.fst+b*x.snd)+(a*y.fst+b*y.snd)
        ring
      · change c*(x.fst+y.fst)+d*(x.snd+y.snd) = (c*x.fst+d*x.snd)+(c*y.fst+d*y.snd)
        ring
    map_smul' := by
      intro r x
      apply (WithLp.equiv 2 _).injective
      apply Prod.ext
      · change a*(r*x.fst)+b*(r*x.snd) = r*(a*x.fst+b*x.snd)
        ring
      · change c*(r*x.fst)+d*(r*x.snd) = r*(c*x.fst+d*x.snd)
        ring }
def realRotation (c s : ℝ) : Plane →L[ℂ] Plane := planeMatrix c (-s) s c

theorem planeMatrix_apply (a b c d : ℂ) (x : Plane) :
    planeMatrix a b c d x = WithLp.toLp 2 (a*x.fst+b*x.snd,c*x.fst+d*x.snd) := rfl

/-- Every operator on the actual ordered plane is given by its two true
columns, including the prescribed coordinate order used in the transfer pencil. -/
theorem matrix_columns (U : Plane →L[ℂ] Plane) :
    U = planeMatrix (U (planeBasis 0)).fst (U (planeBasis 1)).fst
      (U (planeBasis 0)).snd (U (planeBasis 1)).snd := by
  ext1 x
  have split : x = x.fst • planeBasis 0 + x.snd • planeBasis 1 := by
    rw [planeBasis_zero,planeBasis_one]
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · change x.fst = x.fst*(1:ℂ)+x.snd*0
      ring
    · change x.snd = x.fst*(0:ℂ)+x.snd*1
      ring
  conv_lhs => rw [split,map_add,map_smul,map_smul]
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · change x.fst*(U (planeBasis 0)).fst + x.snd*(U (planeBasis 1)).fst = _
    change _ = (U (planeBasis 0)).fst*x.fst+(U (planeBasis 1)).fst*x.snd
    ring
  · change x.fst*(U (planeBasis 0)).snd + x.snd*(U (planeBasis 1)).snd = _
    change _ = (U (planeBasis 0)).snd*x.fst+(U (planeBasis 1)).snd*x.snd
    ring

end Bidisc.Agler
#print axioms Bidisc.Agler.matrix_columns
