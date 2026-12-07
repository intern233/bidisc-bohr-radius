import BaseRadiusTail
import FrozenDegreeTen
namespace Bohr135.Sector
open scoped ComplexOrder MatrixOrder
open Bidisc.CoeffGram BidiscBohr.Certificate BidiscBohr.Certificate.Frozen Optim.BohrRadius Bohr135.Bootstrap Finset
noncomputable section

private abbrev Triangle := (d : Fin 11) × Fin (d.val+1)
private def triIndex (x : Triangle) := index (x.2.val,x.1.val-x.2.val)
private def triFrom (i : Fin 66) : Triangle := ⟨⟨(monomial i).1+(monomial i).2,by
    have h := total_degree_le i; omega⟩,⟨(monomial i).1,by change (monomial i).1<(monomial i).1+(monomial i).2+1; omega⟩⟩
private def triEquiv : Triangle ≃ Fin 66 where
  toFun := triIndex
  invFun := triFrom
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem triMono : ∀ x : Triangle, monomial (triEquiv x)=(x.2.val,x.1.val-x.2.val) := by decide +kernel
private theorem triOrigin : ∀ x : Triangle, triEquiv x=0 ↔ x.1.val=0 := by decide +kernel

theorem raw_sum_eq (a : Coeff) : ∑ i : Fin 66, (if i=0 then 0 else packetRad i * ‖a (monomial i).1 (monomial i).2‖) =
    ∑ n ∈ range 11, (baseRadiusQ:ℝ)^n*actualMass a n := by
  rw [← triEquiv.sum_comp (fun i : Fin 66 => if i=0 then 0 else packetRad i * ‖a (monomial i).1 (monomial i).2‖)]
  rw [Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range (fun n => (baseRadiusQ:ℝ)^n*actualMass a n)]
  apply sum_congr rfl
  intro d _
  by_cases hd : d.val=0
  · simp [actualMass,triOrigin,hd]
  · rw [actualMass,if_neg hd,mul_sum]
    apply sum_congr rfl
    intro j _
    have h0 : triEquiv ⟨d,j⟩≠0 := fun h => hd ((triOrigin _).mp h)
    have hdegree : j.val+(d.val-j.val)=d.val := by omega
    simp only [if_neg h0,packetRad,triMono,hdegree,baseRadiusQ,Rat.cast_div,Rat.cast_ofNat]

theorem frozen_total (H : ℂ × ℂ → ℂ) (a : Coeff) (hH : PositiveReal.Normalized H)
    (ha : HasBidiscCoefficients H a) (hr : ∀ b, (originalResidual b).PosSemidef)
    (hc : ∀ b k, (originalCube b k).PosSemidef) :
    Summable (fun n => (baseRadiusQ:ℝ)^n*actualMass a n) ∧
    ∑' n, (baseRadiusQ:ℝ)^n*actualMass a n<1 := by
  have h := concrete_degree_ten_estimate hH ha hr hc
  rw [raw_sum_eq] at h
  apply base_radius_from_low_layers _ (actualMass_nonneg a) (actualMass_le hH ha)
  simpa [packetB,certificateQ] using h

#print axioms raw_sum_eq
#print axioms frozen_total
end
end Bohr135.Sector
