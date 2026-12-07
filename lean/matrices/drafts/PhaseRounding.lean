import PhasePencil
import DyadicAllowance
open scoped Matrix ComplexOrder MatrixOrder BigOperators
namespace BidiscBohr.Certificate
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
abbrev PhMat (ι : Type*) := Matrix ι ι ℂ

def pencilCost (b : ℝ) (z : ℂ) : ℝ := |b|+2*(|z.re|+|z.im|)

theorem rounded_slot {ε : ℝ} (hε : 0≤ε) (B B₀ U U₀ : PhMat ι) (b : ℝ) (z : ℂ)
    (hB : ∀ i j,‖(B-B₀) i j‖≤ε) (hU : ∀ i j,‖(U-U₀) i j‖≤ε) (i j : ι) :
    ‖((b • B+phasePencil U z)-(b • B₀+phasePencil U₀ z)) i j‖ ≤ pencilCost b z*ε := by
  have he : ((b • B+phasePencil U z)-(b • B₀+phasePencil U₀ z)) i j =
     b • ((B-B₀) i j)+z*((U-U₀) i j)+star z*star ((U-U₀) j i) := by
    simp only [phasePencil,LinearMap.coe_mk,AddHom.coe_mk,Matrix.sub_apply,Matrix.add_apply,
      Matrix.smul_apply,Matrix.conjTranspose_apply,smul_eq_mul,Complex.real_smul,star_sub]
    ring
  rw [he]
  have h1 := norm_add_le (b • ((B-B₀) i j)+z*((U-U₀) i j)) (star z*star ((U-U₀) j i))
  have h2 := norm_add_le (b • ((B-B₀) i j)) (z*((U-U₀) i j))
  simp only [norm_smul,Real.norm_eq_abs,norm_mul,norm_star] at h1 h2
  have hb := mul_le_mul_of_nonneg_left (hB i j) (abs_nonneg b)
  have hu := mul_le_mul_of_nonneg_left (hU i j) (norm_nonneg z)
  have hv := mul_le_mul_of_nonneg_left (hU j i) (norm_nonneg z)
  have hz := mul_le_mul_of_nonneg_right (Complex.norm_le_abs_re_add_abs_im z) hε
  unfold pencilCost
  nlinarith only [h1,h2,hb,hu,hv,hz]

theorem subtract_rounded_packet {ε : ℝ} (hε : 0<ε) (M M₀ : PhMat ι) (X X₀ : κ → PhMat ι)
    (cost : κ → ℝ) (D : PhMat ι) (hM : ∀ i j,‖(M-M₀) i j‖<ε)
    (hX : ∀ k i j,‖(X k-X₀ k) i j‖≤cost k*ε) (hcost : ∀ k,0≤cost k)
    (htrue : ((M+∑ k,X k)-D).IsHermitian)
    (hround : ((M₀+∑ k,X₀ k)-D-(((Fintype.card ι:ℝ)*(1+∑ k,cost k)*ε) • (1:PhMat ι))).PosSemidef) :
    ((M+∑ k,X k)-D).PosSemidef := by
  let E := ((M+∑ k,X k)-D)-((M₀+∑ k,X₀ k)-D)
  let a := ((Fintype.card ι:ℝ)*(1+∑ k,cost k)*ε)
  have hRounded : ((M₀+∑ k,X₀ k)-D).IsHermitian := by
    have hm := hround.isHermitian.add ((Matrix.isHermitian_one : (1:PhMat ι).IsHermitian).smul
      (show IsSelfAdjoint a by simp [IsSelfAdjoint]))
    convert hm using 1
    change _=(_-a • 1)+a • 1
    abel
  have eform : E=(M-M₀)+∑ k,(X k-X₀ k) := by dsimp [E]; rw [Finset.sum_sub_distrib]; abel
  have hh : E.IsHermitian := htrue.sub hRounded
  have hcost' : 0≤∑ k,cost k := Finset.sum_nonneg (fun k _ => hcost k)
  have herr (i j : ι) : ‖E i j‖<(1+∑ k,cost k)*ε := by
    rw [eform,Matrix.add_apply,Matrix.sum_apply]
    have hs := norm_sum_le (s:=Finset.univ) (f:=fun k => (X k-X₀ k) i j)
    have hx := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => hX k i j)
    rw [←Finset.sum_mul] at hx
    have hm := hM i j
    have ha := norm_add_le ((M-M₀) i j) (∑ k,(X k-X₀ k) i j)
    nlinarith only [ha,hm,hs,hx]
  have hp := (dyadic_allowance hh (show 0≤(1+∑ k,cost k)*ε by positivity) herr).posSemidef
  convert hround.add hp using 1
  change _=(_-a • 1)+(((Fintype.card ι:ℝ)*((1+∑ k,cost k)*ε)) • 1+E)
  rw [←mul_assoc]
  dsimp only [E,a]
  abel
end
end BidiscBohr.Certificate
