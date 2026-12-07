import PlaneMatrix
noncomputable section
namespace Bidisc.Agler
open ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

private theorem complex_phase (z : ℂ) : ∃ a : ℂ, ‖a‖=1 ∧ z=(‖z‖:ℂ)*a := by
  by_cases h : z=0
  · exact ⟨1,by simp,by simp [h]⟩
  have hn := norm_ne_zero_iff.mpr h
  have hc : (‖z‖ : ℂ)≠0 := by exact_mod_cast hn
  exact ⟨z/(‖z‖:ℂ),by simp [norm_div,Complex.norm_real,Real.norm_of_nonneg,hn],
    by field_simp⟩

private theorem phase_conj {a : ℂ} (h : ‖a‖=1) : a*conj a=1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h]; norm_num

/-- Two input rotations and one diagonal change of state basis turn every
2-by-2 unitary into the real rotation in the first quadrant. This includes
vanishing diagonal or off-diagonal entries. -/
theorem unitary_gauge (U : Plane ≃ₗᵢ[ℂ] Plane) :
    ∃ (θ : ℝ) (α β γ : ℂ), 0≤θ ∧ θ≤Real.pi/2 ∧ ‖α‖=1 ∧ ‖β‖=1 ∧ ‖γ‖=1 ∧
      ∀ z w : ℂ, ∀ x : Plane, U (pencil z w (pencil 1 γ x)) =
        pencil 1 γ (realRotation (Real.cos θ) (Real.sin θ) (pencil (α*z) (β*w) x)) := by
  let a := (U (planeBasis 0)).fst
  let b := (U (planeBasis 1)).fst
  let c := (U (planeBasis 0)).snd
  let d := (U (planeBasis 1)).snd
  have h0 : ‖a‖^2+‖c‖^2=1 := by
    change ‖(U (planeBasis 0)).fst‖^2+‖(U (planeBasis 0)).snd‖^2=1
    rw [← WithLp.prod_norm_sq_eq_of_L2,U.norm_map,planeBasis.orthonormal.1]; norm_num
  have h1 : ‖b‖^2+‖d‖^2=1 := by
    change ‖(U (planeBasis 1)).fst‖^2+‖(U (planeBasis 1)).snd‖^2=1
    rw [← WithLp.prod_norm_sq_eq_of_L2,U.norm_map,planeBasis.orthonormal.1]; norm_num
  have h0c : a*conj a+c*conj c=1 := by
    simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    exact_mod_cast h0
  have horth : b*conj a+d*conj c=0 := by
    have eq := U.inner_map_map (planeBasis 0) (planeBasis 1)
    rw [planeBasis.orthonormal.2 (by decide : (0:Fin 2)≠1),WithLp.prod_inner_apply] at eq
    exact eq
  let τ := a*d-c*b
  have hb : b = -τ*conj c := by
    dsimp [τ]; linear_combination a*horth-b*h0c
  have hd : d = τ*conj a := by
    dsimp [τ]; linear_combination c*horth-d*h0c
  have ht : ‖τ‖=1 := by
    rw [hb,hd,norm_mul,norm_mul,norm_neg,Complex.norm_conj,Complex.norm_conj,mul_pow,mul_pow] at h1
    rw [← mul_add,add_comm,mul_comm] at h1
    rw [h0,one_mul] at h1
    nlinarith [norm_nonneg τ]
  obtain ⟨α,hα,ea⟩ := complex_phase a
  obtain ⟨ε,hε,ec⟩ := complex_phase c
  let β := τ*conj α
  let γ := ε*conj α
  have hβ : ‖β‖=1 := by simp [β,norm_mul,ht,hα]
  have hγ : ‖γ‖=1 := by simp [γ,norm_mul,hε,hα]
  have hk := phase_conj hα
  have hl := phase_conj hε
  have eβ : b*γ = -(‖c‖:ℂ)*β := by
    rw [hb]; dsimp only [γ,β]
    have cc := congrArg conj ec
    rw [map_mul,Complex.conj_ofReal] at cc
    rw [cc]; linear_combination -(‖c‖:ℂ)*τ*conj α*hl
  have eγ : c = γ*(‖c‖:ℂ)*α := by
    dsimp only [γ]
    calc c = (‖c‖:ℂ)*ε := ec
         _ = ε*conj α*(‖c‖:ℂ)*α := by linear_combination -ε*(‖c‖:ℂ)*hk
  have eδ : d=(‖a‖:ℂ)*β := by
    rw [hd]; dsimp only [β]
    have cc := congrArg conj ea
    rw [map_mul,Complex.conj_ofReal] at cc
    rw [cc]; ring
  let θ := Real.arccos ‖a‖
  have hca : Real.cos θ=‖a‖ := Real.cos_arccos (by linarith [norm_nonneg a])
    (by nlinarith [sq_nonneg ‖c‖,norm_nonneg a])
  have hsc : Real.sin θ=‖c‖ := by
    rw [show θ=Real.arccos ‖a‖ from rfl,Real.sin_arccos,
      show 1-‖a‖^2=‖c‖^2 by linarith,Real.sqrt_sq (norm_nonneg c)]
  refine ⟨θ,α,β,γ,Real.arccos_nonneg _,Real.arccos_le_pi_div_two.mpr (norm_nonneg a),
    hα,hβ,hγ,?_⟩
  intro z w x
  rw [hca,hsc]
  have col : U (pencil z w (pencil 1 γ x)) =
      planeMatrix a b c d (pencil z w (pencil 1 γ x)) :=
    DFunLike.congr_fun (matrix_columns U.toContinuousLinearEquiv.toContinuousLinearMap) _
  rw [col]
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · change a*(z*(1*x.fst))+b*(w*(γ*x.snd)) =
      1*(((‖a‖:ℂ))*((α*z)*x.fst)+(-(‖c‖:ℂ))*((β*w)*x.snd))
    linear_combination (z*x.fst)*ea+(w*x.snd)*eβ
  · change c*(z*(1*x.fst))+d*(w*(γ*x.snd)) =
      γ*(((‖c‖:ℂ))*((α*z)*x.fst)+((‖a‖:ℂ))*((β*w)*x.snd))
    linear_combination (z*x.fst)*eγ+(w*(γ*x.snd))*eδ

end Bidisc.Agler
#print axioms Bidisc.Agler.unitary_gauge
