import ActivePencil
import CompressionLayers

noncomputable section
namespace Bohr135.Bootstrap
open Bidisc.Agler
open scoped InnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The scalar Herglotz moments in the full and polar two-dimensional models
differ by at most 2n² times the true in-plane polar error. -/
theorem active_moment_bound (W : SumSpace E F ≃ₗᵢ[ℂ] SumSpace E F)
    (J : Plane →ₗᵢ[ℂ] SumSpace E F)
    (hJ : ∀ z w : ℂ, ∀ x : Plane, pencil z w (J x)=J (pencil z w x))
    (U : Plane ≃ₗᵢ[ℂ] Plane) {t : ℝ} (ht : 0≤t)
    (hT : ‖compression W J-U.toContinuousLinearEquiv.toContinuousLinearMap‖≤t)
    (v : Plane) (hv : ‖v‖≤1) (ζ : ℂ) (hζ : ‖ζ‖≤1) (n : ℕ) :
    ‖2*⟪J v,((W.toContinuousLinearEquiv.toContinuousLinearMap*pencil (E:=E) (F:=F) ζ 1)^n) (J v)⟫_ℂ-
      2*⟪v,((U.toContinuousLinearEquiv.toContinuousLinearMap*pencil (E:=ℂ) (F:=ℂ) ζ 1)^n) v⟫_ℂ‖≤2*(n:ℝ)^2*t := by
  letI : Nontrivial (SumSpace E F) := J.injective.nontrivial
  let P := activeProj J
  let L := W.toContinuousLinearEquiv.toContinuousLinearMap*pencil (E:=E) (F:=F) ζ 1
  let C := U.toContinuousLinearEquiv.toContinuousLinearMap*pencil (E:=ℂ) (F:=ℂ) ζ 1
  let V := corner J U.toContinuousLinearEquiv.toContinuousLinearMap*pencil ζ 1
  let D := P*L^n*P - V^n*P
  have hjx (x : Plane) : J.toContinuousLinearMap.adjoint (J x)=x := DFunLike.congr_fun J.adjoint_comp_self x
  have hpx (x : Plane) : P (J x)=J x := by change J (J.toContinuousLinearMap.adjoint (J x))=_; rw [hjx]
  have hstep (x : Plane) : V (J x)=J (C x) := by
    change J (U (J.toContinuousLinearMap.adjoint (pencil ζ 1 (J x))))=J (C x)
    rw [hJ,hjx]
    rfl
  have powstep (m : ℕ) : (V^m) (J v)=J ((C^m) v) := by
    induction m with
    | zero => rfl
    | succ m im =>
      rw [pow_succ',pow_succ']
      change V ((V^m) (J v)) = J (C ((C^m) v))
      rw [im,hstep]
  have hip (x : SumSpace E F) : ⟪J v,P x⟫_ℂ=⟪J v,x⟫_ℂ := by
    change ⟪J v,J (J.toContinuousLinearMap.adjoint x)⟫_ℂ=_
    rw [J.inner_map_map]
    exact ContinuousLinearMap.adjoint_inner_right J.toContinuousLinearMap v x
  have he : ⟪J v,D (J v)⟫_ℂ=⟪J v,(L^n) (J v)⟫_ℂ-⟪v,(C^n) v⟫_ℂ := by
    change ⟪J v, P ((L^n) (P (J v))) - (V^n) (P (J v))⟫_ℂ=_
    rw [hpx,inner_sub_right,hip,powstep,J.inner_map_map]
  obtain ⟨hp,hq,_,_,hs,hzp,hnP,hnQ⟩ := complement_projection J
  obtain ⟨hL,hV,hout,hin,hu⟩ := active_pencil_blocks W J hJ U ht hT ζ hζ
  have hd : ‖D‖≤(n:ℝ)^2*t :=
    compare_model_power P (1-P) L V hp hq hs hzp hnP hnQ hL hV ht hout hin hu n
  have hv' := (J.norm_map v).le.trans hv
  have hobs := norm_inner_le_norm (𝕜:=ℂ) (J v) (D (J v))
  have hD := (D.le_opNorm (J v)).trans (mul_le_of_le_one_right (norm_nonneg D) hv')
  have hh := hobs.trans ((mul_le_of_le_one_left (norm_nonneg _) hv').trans hD)
  change ‖2*⟪J v,(L^n) (J v)⟫_ℂ-2*⟪v,(C^n) v⟫_ℂ‖≤_
  rw [← mul_sub,← he,norm_mul]
  norm_num only [Complex.norm_ofNat]
  linarith only [hh,hd]

#print axioms active_moment_bound
end Bohr135.Bootstrap
