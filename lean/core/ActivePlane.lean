import StateResolvent

/-! The two-dimensional active coordinate plane of a bidisc unitary model.
The orthogonal projection onto this plane commutes with every bidisc pencil. -/
noncomputable section
namespace Bidisc.Agler
open ContinuousLinearMap
open scoped InnerProductSpace
abbrev Plane := SumSpace ℂ ℂ
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Choose a unit vector pointing along x. A supplied spare direction also
handles x=0 without a division or nondegeneracy hypothesis. -/
theorem unit_direction (u : E) (hu : ‖u‖=1) (x : E) :
    ∃ e : E, ‖e‖=1 ∧ (‖x‖ : ℂ) • e = x := by
  by_cases h : x=0
  · exact ⟨u,hu,by simp [h]⟩
  have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have hc : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast h0
  refine ⟨(‖x‖ : ℂ)⁻¹ • x,?_,?_⟩
  · simp [norm_smul,Complex.norm_real,Real.norm_of_nonneg,h0]
  · rw [smul_smul,mul_inv_cancel₀ hc,one_smul]

def activeMap (e : E) (f : F) (he : ‖e‖=1) (hf : ‖f‖=1) :
    Plane →ₗᵢ[ℂ] SumSpace E F where
  toFun x := WithLp.toLp 2 (x.fst • e,x.snd • f)
  map_add' x y := by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext <;> exact add_smul _ _ _
  map_smul' c x := by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext <;> exact mul_smul _ _ _
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [WithLp.prod_norm_sq_eq_of_L2]
    change ‖x.fst • e‖^2 + ‖x.snd • f‖^2 = ‖x.fst‖^2+‖x.snd‖^2
    simp [norm_smul,he,hf]

theorem activeMap_pencil (e : E) (f : F) (he : ‖e‖=1) (hf : ‖f‖=1)
    (z w : ℂ) (a : Plane) :
    pencil z w (activeMap e f he hf a) = activeMap e f he hf (pencil z w a) := by
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext <;> exact (mul_smul _ _ _).symm

/-- An actual orthogonal embedding of the two coordinate axes containing the
state, with coordinates equal to the two nonnegative component norms. -/
theorem exists_active_plane (v : SumSpace E F) (u : E) (t : F) (hu : ‖u‖=1) (ht : ‖t‖=1) :
    ∃ J : Plane →ₗᵢ[ℂ] SumSpace E F,
      J (WithLp.toLp 2 ((‖v.fst‖:ℂ),(‖v.snd‖:ℂ))) = v ∧
      ∀ z w : ℂ, ∀ x : Plane, pencil z w (J x) = J (pencil z w x) := by
  obtain ⟨e,he,hv⟩ := unit_direction u hu v.fst
  obtain ⟨f,hf,hw⟩ := unit_direction t ht v.snd
  exact ⟨activeMap e f he hf, (WithLp.equiv 2 _).injective (Prod.ext hv hw),activeMap_pencil e f he hf⟩

variable [CompleteSpace E] [CompleteSpace F]

theorem pencil_adjoint (z w : ℂ) : (pencil (E:=E) (F:=F) z w).adjoint =
    pencil (star z) (star w) := by
  ext1 x
  apply ext_inner_right ℂ
  intro y
  rw [adjoint_inner_left,WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  change ⟪x.fst,z • y.fst⟫_ℂ + ⟪x.snd,w • y.snd⟫_ℂ =
    ⟪star z • x.fst,y.fst⟫_ℂ + ⟪star w • x.snd,y.snd⟫_ℂ
  simp [inner_smul_left,inner_smul_right]

def activeProj (J : Plane →ₗᵢ[ℂ] SumSpace E F) :=
  J.toContinuousLinearMap.comp J.toContinuousLinearMap.adjoint

theorem activeProj_idem (J : Plane →ₗᵢ[ℂ] SumSpace E F) :
    activeProj J * activeProj J = activeProj J := by
  ext1 x
  change J ((J.toContinuousLinearMap.adjoint ∘L J.toContinuousLinearMap)
    (J.toContinuousLinearMap.adjoint x)) = J (J.toContinuousLinearMap.adjoint x)
  rw [J.adjoint_comp_self]; rfl

theorem activeProj_selfAdjoint (J : Plane →ₗᵢ[ℂ] SumSpace E F) :
    star (activeProj J) = activeProj J := by
  simp [activeProj,star_eq_adjoint,adjoint_comp]

theorem activeProj_pencil (J : Plane →ₗᵢ[ℂ] SumSpace E F)
    (h : ∀ z w : ℂ, ∀ x : Plane, pencil z w (J x) = J (pencil z w x))
    (z w : ℂ) : Commute (pencil z w) (activeProj J) := by
  have first (a b : ℂ) : (pencil a b).comp J.toContinuousLinearMap =
      J.toContinuousLinearMap.comp (pencil a b) := ContinuousLinearMap.ext (h a b)
  have second := congrArg adjoint (first (star z) (star w))
  simp only [adjoint_comp,pencil_adjoint,star_star] at second
  ext1 x
  change pencil z w (J (J.toContinuousLinearMap.adjoint x)) =
      J (J.toContinuousLinearMap.adjoint (pencil z w x))
  rw [h]
  exact congrArg J (DFunLike.congr_fun second x).symm

end Bidisc.Agler
#print axioms Bidisc.Agler.exists_active_plane
#print axioms Bidisc.Agler.activeProj_pencil
