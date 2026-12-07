import FrozenPhaseGoal
import PhasePencil
import SchurRemainder
open scoped BigOperators ComplexConjugate MatrixOrder ComplexOrder
namespace BidiscBohr.Certificate.Frozen
open Bidisc.CoeffGram Bohr135.Sector BidiscBohr.SchurCert
noncomputable section
abbrev actualU (k : Fin 63) := shiftDual (J true) (matrixMode k)
abbrev actualB (k : Fin 63) := trueBase (matrixP true k) (matrixQ true k) (actualU k)
abbrev actualM := shiftDual (J true) matrixBase-∑ k,actualB k
abbrev Rmode (u : Fin 66 → ℂ) (k : Fin 63) :=
    actualB k+phasePencil (actualU k) (u (hotIndex k))

theorem frozen_shift_sum (u : Fin 66 → ℂ) : frozenShift u true=actualM+∑ k,Rmode u k := by
  change shiftLin (J true) (phaseDual matrixBase matrixMode u) = _
  simp only [phaseDual,map_add,map_sum,map_smul,shiftLin_adj,actualM,Rmode,phasePencil,
    LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_add_distrib]
  change (shiftDual (J true) matrixBase+_)=(shiftDual (J true) matrixBase-_)+(_+_)
  abel

theorem circle_Rmode (k : Fin 63) (h : (originalCube true k).PosDef) (z : ℂ) (hz : ‖z‖=1) :
    (actualB k+phasePencil (actualU k) z).PosSemidef := by
  have hp : (matrixP true k).PosDef := h.submatrix (e:=Sum.inl) (fun _ _ e => Sum.inl.inj e)
  have hq : (matrixQ true k).PosDef := h.submatrix (e:=Sum.inr) (fun _ _ e => Sum.inr.inj e)
  have hu : star z*z=1 := by
    rw [Complex.star_def,mul_comm,Complex.mul_conj,←Complex.sq_norm,hz,one_pow,Complex.ofReal_one]
  exact schur_phase_posSemidef _ _ _ _ hu hp.posSemidef hq.posSemidef
    ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit)
    ((Matrix.isUnit_iff_isUnit_det _).mp hq.isUnit)

theorem selected_modes_lower (u : Fin 66 → ℂ) (hu : ∀ i,‖u i‖=1)
    (h : ∀ k,(originalCube true k).PosDef) (s : Finset (Fin 63)) :
    (frozenShift u true-(actualM+∑ k∈s,Rmode u k)).PosSemidef := by
  have he : frozenShift u true-(actualM+∑ k∈s,Rmode u k)=∑ k∈Finset.univ\s,Rmode u k := by
    rw [frozen_shift_sum,← Finset.sum_sdiff (Finset.subset_univ s)]
    abel
  rw [he]
  exact Matrix.posSemidef_sum _ (fun k _ => circle_Rmode k (h k) _ (hu _))
end
end BidiscBohr.Certificate.Frozen
