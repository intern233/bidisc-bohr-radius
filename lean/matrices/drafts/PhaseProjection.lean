import PhaseAggregate
open scoped ComplexOrder MatrixOrder BigOperators
namespace BidiscBohr.Certificate.Frozen
open Bohr135.Sector Bidisc.CoeffGram Bands
noncomputable section

def weightBand (k : Fin 7) : ℝ :=
  ![(639303529/1000000000:ℝ),80840917/125000000,639303529/1000000000,78207651/125000000,
      159412323/250000000,159412323/250000000,78207651/125000000] k
def centerBand (k : Fin 7) : ℂ :=
  ![(⟨884/1765,585/1412⟩:ℂ),⟨48339/117940,-2975/5897⟩,⟨884/1765,585/1412⟩,
     ⟨6643/53780,1716/2689⟩,⟨1889667/3492820,-62920/174641⟩,
     ⟨1889667/3492820,-62920/174641⟩,⟨6643/53780,1716/2689⟩] k

def centerPencil (k : Fin 7) : M66 :=
  weightBand k • actualB (bandIndex k)+phasePencil (actualU (bandIndex k)) (centerBand k)

theorem band_gap (hc : ∀ k,(originalCube true k).PosDef) (u : Fin 66 → ℂ) (k : Fin 7)
    (h : Fits (lowerBand k) (upperBand k) (u (bandMode k)) (negativeBand k)) :
    (Rmode u (bandIndex k)-centerPencil k).PosSemidef := by
  obtain ⟨t,hl,hh,he⟩ := h
  change ((actualB _+phasePencil _ (u (bandMode k)))-centerPencil k).PosSemidef
  rw [he]
  have hs := circle_Rmode (bandIndex k) (hc _)
  fin_cases k
  · dsimp only [centerPencil, weightBand, centerBand, negativeBand, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.head_cons]
    exact lower3 _ _ hs (by norm_num [lowerBand] at hl; linarith) (by norm_num [upperBand] at hh; linarith)
  · dsimp only [centerPencil, weightBand, centerBand, negativeBand, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.head_cons]
    exact lower4 _ _ hs (by norm_num [lowerBand] at hl; linarith) (by norm_num [upperBand] at hh; linarith)
  · dsimp only [centerPencil, weightBand, centerBand, negativeBand, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.head_cons]
    exact lower5 _ _ hs (by norm_num [lowerBand] at hl; linarith) (by norm_num [upperBand] at hh; linarith)
  · dsimp only [centerPencil, weightBand, centerBand, negativeBand, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.head_cons]
    exact lower6 _ _ hs (by norm_num [lowerBand] at hl; linarith) (by norm_num [upperBand] at hh; linarith)
  · dsimp only [centerPencil, weightBand, centerBand, negativeBand, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.head_cons]
    exact lower7 _ _ hs (by norm_num [lowerBand] at hl; linarith) (by norm_num [upperBand] at hh; linarith)
  · dsimp only [centerPencil, weightBand, centerBand, negativeBand, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.head_cons]
    exact lower8 _ _ hs (by norm_num [lowerBand] at hl; linarith) (by norm_num [upperBand] at hh; linarith)
  · dsimp only [centerPencil, weightBand, centerBand, negativeBand, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.head_cons]
    exact lower9 _ _ hs (by norm_num [lowerBand] at hl; linarith) (by norm_num [upperBand] at hh; linarith)

abbrev NZ := {j : Fin 66 // j≠0}
def AcceptedProjection := ((actualM+∑ k,centerPencil k).submatrix ((↑) : NZ → Fin 66) ((↑) : NZ → Fin 66)
       -(7/2000:ℝ) • modeSelector activeMode).PosSemidef

theorem one_project (hc : ∀ k,(originalCube true k).PosDef) (hp : AcceptedProjection)
    (u : Fin 66 → ℂ) (hu : ∀ i,‖u i‖=1)
    (h : ∀ k,Fits (lowerBand k) (upperBand k) (u (bandMode k)) (negativeBand k)) :
    Proj u true := by
  have H := selected_modes_lower u hu hc (Finset.univ.map bandEmbed)
  rw [Finset.sum_map] at H
  change (frozenShift u true-(actualM+∑ x,Rmode u (bandIndex x))).PosSemidef at H
  have T := Matrix.posSemidef_sum Finset.univ (fun k _ => band_gap hc u k (h k))
  rw [Finset.sum_sub_distrib] at T
  have mid : (frozenShift u true-(actualM+∑ k,centerPencil k)).PosSemidef := by
    convert H.add T using 1
    abel
  obtain hc' := (mid.submatrix ((↑) : NZ → Fin 66)).add hp
  change ((frozenShift u true).submatrix _ _-_).PosSemidef
  convert hc' using 1
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.add_apply]
  abel
end
end BidiscBohr.Certificate.Frozen
