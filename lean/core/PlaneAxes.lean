import ActivePlane

noncomputable section
namespace Bidisc.Agler

/-- The ordered active basis, with the first entry along the z-axis and
the second along the w-axis, including the usual Fin 2 spectral convention. -/
def planeBasis : OrthonormalBasis (Fin 2) ℂ Plane :=
  ((OrthonormalBasis.singleton (Fin 1) ℂ).prod (OrthonormalBasis.singleton (Fin 1) ℂ)).reindex
    (finSumFinEquiv (m:=1) (n:=1))

theorem planeBasis_zero : planeBasis 0 = WithLp.toLp 2 ((1:ℂ),(0:ℂ)) := by
  rw [planeBasis,OrthonormalBasis.reindex_apply]
  have hin : (finSumFinEquiv (m:=1) (n:=1)).symm 0 = Sum.inl 0 := by decide
  simp [hin,OrthonormalBasis.prod_apply]
theorem planeBasis_one : planeBasis 1 = WithLp.toLp 2 ((0:ℂ),(1:ℂ)) := by
  rw [planeBasis,OrthonormalBasis.reindex_apply]
  have hin : (finSumFinEquiv (m:=1) (n:=1)).symm 1 = Sum.inr 0 := by decide
  simp [hin,OrthonormalBasis.prod_apply]

theorem plane_finrank : Module.finrank ℂ Plane=2 := by
  simp only [Module.finrank_eq_card_basis planeBasis.toBasis,Fintype.card_fin]

end Bidisc.Agler
#print axioms Bidisc.Agler.planeBasis_zero
