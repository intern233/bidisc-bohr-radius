import AllPhaseVertices
import AllDirection0Cubes
import PhaseRecipeBindingFinal
import RecipePhaseScaling
import PhaseTargetEntries
import PhaseRounding
import SchurFullResult
import SchurUResult
import PhaseSwapAll
import ZSwapAll

open scoped BigOperators MatrixOrder ComplexOrder ComplexConjugate
open Matrix Bidisc.CoeffGram Bohr135.Sector BidiscBohr.SchurCert
open BidiscBohr.Certificate BidiscBohr.Certificate.Frozen BidiscBohr.Certificate.FrozenPhase
open BidiscBohr.Certificate.ArcPacket BidiscBohr.Certificate.Bands

noncomputable section
namespace BidiscBohr.Certificate.Frozen

def frozenU (k : Fin 7) : M66 := fun i j => (dyadicU k i j : ℂ) / 2 ^ 50

private theorem absv_cast (q : Rat) : ((absv q : Rat) : ℝ) = |(q : ℝ)| := by
  unfold absv
  split_ifs with h
  · have hr : (q : ℝ) < 0 := by exact_mod_cast h
    rw [abs_of_neg hr]; push_cast; rfl
  · have hr : 0 ≤ (q : ℝ) := by exact_mod_cast (not_lt.mp h)
    rw [abs_of_nonneg hr]

private theorem slot_cast (p : Rat × Rat) (b : Rat) :
    ((slot p b : Rat) : ℝ) = pencilCost (b : ℝ) (pointC p) := by
  simp only [slot, pencilCost, pointC, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, absv_cast]

private theorem rationalMatrix_append (cut : Nat) (ts₁ ts₂ : List RTerm) :
    rationalMatrix cut (ts₁ ++ ts₂) = rationalMatrix cut ts₁ + rationalMatrix cut ts₂ := by
  ext i j
  simp only [rationalMatrix, Matrix.add_apply, List.map_append, List.sum_append]

private theorem rationalMatrix_cons (cut : Nat) (t : RTerm) (ts : List RTerm) :
    rationalMatrix cut (t :: ts) = rationalMatrix cut [t] + rationalMatrix cut ts := by
  ext i j
  simp only [rationalMatrix, Matrix.add_apply, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]

private theorem rationalMatrix_filter_ne_zero (cut : Nat) (ts : List RTerm) :
    rationalMatrix cut (ts.filter fun t => decide (t.2.2 ≠ 0)) = rationalMatrix cut ts := by
  ext i j
  simp only [rationalMatrix]
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases h : t.2.2 = 0
    · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        rationalEntry, Rat.cast_zero, zero_div, zero_mul, zero_add]
      exact ih
    · simp only [h, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
      rw [ih]

private theorem rationalMatrix_main :
    rationalMatrix 0 [(.main, false, 1)] = frozenM := by
  ext i j
  simp only [rationalMatrix, rationalEntry, frozenM, basisEntry, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, Bool.false_eq_true, ↓reduceIte, Rat.cast_one]
  ring

private theorem rationalMatrix_identity (cut : Nat) (q : Rat) :
    rationalMatrix cut [(.identity, false, q)] =
      (((q : ℝ) / (2 : ℝ) ^ 50) • (1 : Matrix (Fin (66 - cut)) (Fin (66 - cut)) ℂ)) := by
  ext i j
  simp only [rationalMatrix, rationalEntry, basisEntry, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, Bool.false_eq_true, ↓reduceIte, mul_one,
    Matrix.smul_apply, Matrix.one_apply, Complex.real_smul]
  by_cases h : i = j
  · subst h; simp only [↓reduceIte, Int.cast_one, mul_one]; push_cast; rfl
  · have hv : i.val + cut ≠ j.val + cut := fun e => h (Fin.ext (by omega))
    simp only [h, hv, ↓reduceIte, Int.cast_zero, mul_zero]

private theorem rationalMatrix_mode_zero (m : Nat) (hk : m - 3 < 7) (b : Rat) (p : Rat × Rat) :
    rationalMatrix 0 (RationalMode m b p) =
      (b : ℝ) • frozenB ⟨m - 3, hk⟩ + phasePencil (frozenU ⟨m - 3, hk⟩) (pointC p) := by
  let k : Fin 7 := ⟨m - 3, hk⟩
  ext i j
  simp only [RationalMode, hk, ↓reduceDIte, rationalMatrix, rationalEntry, basisEntry,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Bool.false_eq_true, ↓reduceIte, mul_one, Matrix.add_apply, Matrix.smul_apply,
    frozenB, phasePencil, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_apply,
    frozenU, pointC, Complex.real_smul, Complex.star_def, smul_eq_mul]
  have hstar : (starRingEnd ℂ) ((dyadicU k j i : ℂ) / 2 ^ 50) = (dyadicU k j i : ℂ) / 2 ^ 50 := by
    simp [map_div₀, map_pow, Complex.conj_ofNat]
  have hp : (⟨(p.1 : ℝ), (p.2 : ℝ)⟩ : ℂ) = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hps : (starRingEnd ℂ) (⟨(p.1 : ℝ), (p.2 : ℝ)⟩ : ℂ) = (p.1 : ℂ) - (p.2 : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hstar, hps, hp]
  push_cast
  ring

private theorem rationalMatrix_extra (obs : Bool) :
    rationalMatrix 0 (if obs then
      [(.observationReal, false, -(2 ^ 50 : Rat) / (10000 * 2300)),
       (.observationImag, true, -(2 ^ 50 : Rat) / (10000 * 2300))]
      else [(.initial, false, -(2021 : Rat) * (2 ^ 50) / 1000000000)]) =
      -required obs := by
  cases obs with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, required, E00]
    ext i j
    have hi := congrFun (congrFun initial_table i) j
    change ((basisEntry .initial i j : ℤ) : ℂ) = Matrix.single 0 0 (1 : ℂ) i j at hi
    simp only [rationalMatrix, rationalEntry, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Bool.false_eq_true, ↓reduceIte, mul_one,
      Matrix.neg_apply, Matrix.smul_apply, Complex.real_smul, hi]
    push_cast
    ring
  | true =>
    simp only [↓reduceIte, required, Obs]
    ext i j
    have ho := congrFun (congrFun observation_table i) j
    change ((basisEntry .observationReal i j : ℤ) : ℂ) +
        Complex.I * ((basisEntry .observationImag i j : ℤ) : ℂ) =
      (10000 : ℝ) • observationMatrix 0 firstModes (predictedRow false true) i j at ho
    simp only [rationalMatrix, rationalEntry, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Bool.false_eq_true, ↓reduceIte, mul_one,
      Matrix.neg_apply, Matrix.smul_apply, Complex.real_smul] at ho ⊢
    push_cast at ho ⊢
    linear_combination -((1 : ℂ) / (10000 * 2300)) * ho

private theorem phasePencil_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (z : ℂ) : (phasePencil U z).IsHermitian := by
  rw [Matrix.IsHermitian]
  simp only [phasePencil, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, star_star]
  abel

private theorem actualB_isHermitian (k : Fin 63) : (actualB k).IsHermitian := by
  have hc := all_original_cubes_dir0 k
  have hp : (matrixP true k).PosDef := hc.submatrix (e := Sum.inl) (fun _ _ e => Sum.inl.inj e)
  have hq : (matrixQ true k).PosDef := hc.submatrix (e := Sum.inr) (fun _ _ e => Sum.inr.inj e)
  have hpi : (matrixP true k)⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hp.isHermitian.eq]
  have hqi : (matrixQ true k)⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hq.isHermitian.eq]
  rw [Matrix.IsHermitian]
  unfold actualB trueBase
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hp.isHermitian.eq, hq.isHermitian.eq, hpi.eq, hqi.eq,
    star_trivial, Matrix.mul_assoc]

private theorem actualM_isHermitian : actualM.IsHermitian := by
  have hr := verified_original_residual_dir0.isHermitian
  have hpq : (∑ k : Fin 63, (matrixP true k + matrixQ true k)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl; intro k _
    have hc := all_original_cubes_dir0 k
    have hp : (matrixP true k).IsHermitian := (hc.submatrix (e := Sum.inl) (fun _ _ e => Sum.inl.inj e)).isHermitian
    have hq : (matrixQ true k).IsHermitian := (hc.submatrix (e := Sum.inr) (fun _ _ e => Sum.inr.inj e)).isHermitian
    rw [Matrix.conjTranspose_add, hp.eq, hq.eq]
  have hbase : (shiftDual (J true) matrixBase).IsHermitian := by
    have he : shiftDual (J true) matrixBase = originalResidual true + ∑ k, (matrixP true k + matrixQ true k) := by
      unfold originalResidual; abel
    rw [he]; exact hr.add hpq
  have hsumB : (∑ k : Fin 63, actualB k).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun k _ => (actualB_isHermitian k).eq)
  exact hbase.sub hsumB

private theorem required_isHermitian (obs : Bool) : (required obs).IsHermitian := by
  cases obs with
  | false =>
    change E00.IsHermitian
    have h1 : (Matrix.single (0 : Fin 66) (0 : Fin 66) (1 : ℂ)).IsHermitian := by
      ext i j; simp only [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
      split_ifs <;> simp
    exact h1.smul (by simp [IsSelfAdjoint])
  | true =>
    change (Obs false true).IsHermitian
    have hobs : (observationMatrix 0 firstModes (predictedRow false true)).PosSemidef :=
      Matrix.posSemidef_sum Finset.univ (fun i _ => Matrix.posSemidef_vecMulVec_self_star _)
    exact (hobs.smul (by norm_num : (0 : ℝ) ≤ (2300 : ℝ)⁻¹)).isHermitian

private theorem all_recipe_den_pos : KernelMatrix.allUpTo (fun i =>
    if hi : i < 504 then decide (0 < (originalRecipe ⟨i, hi⟩).den) else false) 504 = true := by
  set_option maxRecDepth 200000 in
  set_option maxHeartbeats 0 in decide +kernel

private theorem sourceRow_bounds_check : KernelMatrix.allUpTo (fun i =>
    match sourceRow i with
    | none => false
    | some v => decide (3 ≤ v.firstMode ∧ v.firstMode < 10 ∧
        (v.secondMode = 0 ∨ (3 ≤ v.secondMode ∧ v.secondMode < 10)))) 503 = true := by
  set_option maxRecDepth 200000 in
  set_option maxHeartbeats 0 in decide +kernel

private theorem sourceRow_none_ge {i : Nat} (hi : 503 ≤ i) : sourceRow i = none := by
  by_cases h504 : i < 504
  · have h503 : i = 503 := by omega
    subst h503; decide
  · unfold sourceRow; simp [h504]

theorem verified_accepted_rows : AcceptedRows := by
  intro i v hv
  have hi503 : i < 503 := by
    by_contra hge
    have hnone := sourceRow_none_ge (by omega : 503 ≤ i)
    rw [hnone] at hv; cases hv
  have hi504 : i < 504 := by omega
  let idx : Fin 504 := ⟨i, hi504⟩
  have hden : 0 < (originalRecipe idx).den := by
    have h := (KernelMatrix.allUpTo_spec _ _).mp all_recipe_den_pos i hi504
    simp only [hi504, ↓reduceDIte, decide_eq_true_eq] at h
    exact h
  have hbind : binding i = true := all_recipe_bindings idx
  simp only [binding, hi504, ↓reduceDIte, show i ≠ 503 by omega, ↓reduceIte, hv,
    Bool.and_eq_true, decide_eq_true_eq] at hbind
  have hcut : (originalRecipe idx).cut = 0 := hbind.1
  have hterms : readTerms (originalRecipe idx).terms (originalRecipe idx).den = arcTerms v := hbind.2
  have hrat := rational_recipe_pos (originalRecipe idx) hden (all_submitted_posSemidef idx)
  rw [hterms] at hrat
  have hrat0 : (rationalMatrix 0 (arcTerms v)).PosSemidef := by
    have h66 : 66 - (originalRecipe idx).cut = 66 - 0 := by rw [hcut]
    have hsub := hrat.submatrix (finCongr h66.symm)
    convert hsub using 1
    ext a b
    simp only [rationalMatrix, rationalEntry, Matrix.submatrix_apply, finCongr_apply,
      Fin.val_cast, hcut]
  have hm := (KernelMatrix.allUpTo_spec _ _).mp sourceRow_bounds_check i hi503
  simp only [hv, decide_eq_true_eq] at hm
  obtain ⟨hf1, hf2, hs2⟩ := hm
  have hfk : v.firstMode - 3 < 7 := by omega
  let k1 : Fin 7 := ⟨v.firstMode - 3, hfk⟩
  have hsm1 : sourceMode v.firstMode = bandIndex k1 := by
    ext; simp [sourceMode, bandIndex, k1, Nat.mod_eq_of_lt (by omega : v.firstMode - 3 < 63)]
  have hε : (0 : ℝ) < 1 / (2 : ℝ) ^ 50 := by positivity
  by_cases hsec : v.secondMode = 0
  · -- Single active mode
    let X : Unit → M66 := fun _ => (1 : ℝ) • cB v.firstMode + cF v.firstMode (pointC v.firstPhase)
    let X₀ : Unit → M66 := fun _ => (1 : ℝ) • frozenB k1 + phasePencil (frozenU k1) (pointC v.firstPhase)
    let cost : Unit → ℝ := fun _ => pencilCost 1 (pointC v.firstPhase)
    have hres := subtract_rounded_packet (ι := Fin 66) (κ := Unit) hε actualM frozenM X X₀ cost
      (required v.observer)
      (fun a b => actual_M_enclosure a b)
      (fun _ a b => by
        dsimp only [X, X₀, cost, cB, cF]
        rw [hsm1]
        exact rounded_slot hε.le (actualB (bandIndex k1)) (frozenB k1) (actualU (bandIndex k1)) (frozenU k1)
          1 (pointC v.firstPhase)
          (fun p q => (actual_B_enclosure k1 p q).le)
          (fun p q => (actual_U_enclosure k1 p q).le) a b)
      (fun _ => by unfold cost pencilCost; positivity)
      (by
        have hX : (∑ u : Unit, X u).IsHermitian := by
          simp only [Finset.univ_unique, Finset.sum_singleton, X, cB, cF, one_smul]
          exact (actualB_isHermitian _).add (phasePencil_isHermitian _ _)
        exact (actualM_isHermitian.add hX).sub (required_isHermitian v.observer))
      (by
        convert hrat0 using 1
        unfold arcTerms
        rw [rationalMatrix_filter_ne_zero, hsec]
        simp only [↓reduceIte, List.append_nil]
        rw [rationalMatrix_append, rationalMatrix_append, rationalMatrix_append,
          rationalMatrix_main, rationalMatrix_mode_zero v.firstMode hfk 1 v.firstPhase,
          rationalMatrix_identity, rationalMatrix_extra]
        ext a b
        simp only [Finset.univ_unique, Finset.sum_singleton, X₀, cost, Fintype.card_fin,
          Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
          Complex.real_smul, Rat.cast_neg, Rat.cast_mul, Rat.cast_add, Rat.cast_one,
          Rat.cast_ofNat, add_zero, slot_cast, k1]
        push_cast
        ring)
    unfold recordedLMI
    simp only [hsec, ↓reduceIte, add_zero, Finset.univ_unique, Finset.sum_singleton, X, one_smul] at hres ⊢
    convert hres using 1; abel
  · -- Pair of active modes
    have hsk : v.secondMode - 3 < 7 := by omega
    let k2 : Fin 7 := ⟨v.secondMode - 3, hsk⟩
    have hsm2 : sourceMode v.secondMode = bandIndex k2 := by
      ext; simp [sourceMode, bandIndex, k2, Nat.mod_eq_of_lt (by omega : v.secondMode - 3 < 63)]
    let X : Bool → M66 := fun b =>
      if b then (1 : ℝ) • cB v.secondMode + cF v.secondMode (pointC v.secondPhase)
      else (1 : ℝ) • cB v.firstMode + cF v.firstMode (pointC v.firstPhase)
    let X₀ : Bool → M66 := fun b =>
      if b then (1 : ℝ) • frozenB k2 + phasePencil (frozenU k2) (pointC v.secondPhase)
      else (1 : ℝ) • frozenB k1 + phasePencil (frozenU k1) (pointC v.firstPhase)
    let cost : Bool → ℝ := fun b =>
      if b then pencilCost 1 (pointC v.secondPhase) else pencilCost 1 (pointC v.firstPhase)
    have hres := subtract_rounded_packet (ι := Fin 66) (κ := Bool) hε actualM frozenM X X₀ cost
      (required v.observer)
      (fun a b => actual_M_enclosure a b)
      (fun b a c => by
        cases b
        · simp only [X, X₀, cost, cB, cF, Bool.false_eq_true, ↓reduceIte, hsm1]
          exact rounded_slot hε.le (actualB (bandIndex k1)) (frozenB k1) (actualU (bandIndex k1)) (frozenU k1)
            1 (pointC v.firstPhase)
            (fun p q => (actual_B_enclosure k1 p q).le)
            (fun p q => (actual_U_enclosure k1 p q).le) a c
        · simp only [X, X₀, cost, cB, cF, ↓reduceIte, hsm2]
          exact rounded_slot hε.le (actualB (bandIndex k2)) (frozenB k2) (actualU (bandIndex k2)) (frozenU k2)
            1 (pointC v.secondPhase)
            (fun p q => (actual_B_enclosure k2 p q).le)
            (fun p q => (actual_U_enclosure k2 p q).le) a c)
      (fun b => by cases b <;> dsimp only [cost] <;> unfold pencilCost <;> positivity)
      (by
        have hX : (∑ b : Bool, X b).IsHermitian := by
          rw [Fintype.sum_bool]
          simp only [X, ↓reduceIte, Bool.false_eq_true, one_smul]
          exact ((actualB_isHermitian _).add (phasePencil_isHermitian _ _)).add
            ((actualB_isHermitian _).add (phasePencil_isHermitian _ _))
        exact (actualM_isHermitian.add hX).sub (required_isHermitian v.observer))
      (by
        convert hrat0 using 1
        unfold arcTerms
        rw [rationalMatrix_filter_ne_zero]
        simp only [hsec, ↓reduceIte]
        rw [rationalMatrix_append, rationalMatrix_append, rationalMatrix_append, rationalMatrix_append,
          rationalMatrix_main, rationalMatrix_mode_zero v.firstMode hfk 1 v.firstPhase,
          rationalMatrix_mode_zero v.secondMode hsk 1 v.secondPhase,
          rationalMatrix_identity, rationalMatrix_extra]
        ext a b
        simp only [Fintype.sum_bool, X₀, cost, Fintype.card_fin, ↓reduceIte, Bool.false_eq_true,
          Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
          Complex.real_smul, Rat.cast_neg, Rat.cast_mul, Rat.cast_add, Rat.cast_one,
          Rat.cast_ofNat, slot_cast, k1, k2]
        push_cast
        ring)
    unfold recordedLMI
    simp only [hsec, ↓reduceIte, Fintype.sum_bool, X, Bool.false_eq_true, one_smul] at hres ⊢
    convert hres using 1; abel

private theorem rationalMatrix_cut1_submatrix (ts : List RTerm) :
    rationalMatrix 1 ts = (rationalMatrix 0 ts).submatrix (fun i : Fin 65 => ⟨i.val + 1, by omega⟩)
      (fun j : Fin 65 => ⟨j.val + 1, by omega⟩) := by
  ext i j
  simp only [rationalMatrix, rationalEntry, Matrix.submatrix_apply, Nat.add_zero]

private theorem rationalMatrix_head :
    rationalMatrix 1 [(.head, false, -(7 : Rat) * (2 ^ 50) / 2000)] =
      -((7 / 2000 : ℝ) • (modeSelector activeMode).submatrix nzIndex nzIndex) := by
  ext i j
  have hh := congrFun (congrFun head_table i) j
  change ((basisEntry .head (i.val + 1) (j.val + 1) : ℤ) : ℂ) =
    (modeSelector activeMode).submatrix nzIndex nzIndex i j at hh
  simp only [rationalMatrix, rationalEntry, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, Bool.false_eq_true, ↓reduceIte, mul_one,
    Matrix.neg_apply, Matrix.smul_apply, Complex.real_smul, hh]
  push_cast
  ring

private theorem last_modes_eq :
    rationalMatrix 0 ((rationalBands.zipIdx).flatMap fun z => RationalMode (z.2 + 3) z.1.coeff (z.1.x, z.1.y)) =
      ∑ k : Fin 7, (weightBand k • frozenB k + phasePencil (frozenU k) (centerBand k)) := by
  change rationalMatrix 0 (
    RationalMode 3 (639303529/1000000000) (884/1765, 585/1412) ++
    RationalMode 4 (80840917/125000000) (48339/117940, -2975/5897) ++
    RationalMode 5 (639303529/1000000000) (884/1765, 585/1412) ++
    RationalMode 6 (78207651/125000000) (6643/53780, 1716/2689) ++
    RationalMode 7 (159412323/250000000) (1889667/3492820, -62920/174641) ++
    RationalMode 8 (159412323/250000000) (1889667/3492820, -62920/174641) ++
    RationalMode 9 (78207651/125000000) (6643/53780, 1716/2689)) = _
  simp only [rationalMatrix_append,
    rationalMatrix_mode_zero 3 (by decide), rationalMatrix_mode_zero 4 (by decide),
    rationalMatrix_mode_zero 5 (by decide), rationalMatrix_mode_zero 6 (by decide),
    rationalMatrix_mode_zero 7 (by decide), rationalMatrix_mode_zero 8 (by decide),
    rationalMatrix_mode_zero 9 (by decide),
    Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [weightBand, centerBand, pointC, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat]
  abel

private theorem last_err_eq :
    ((1 + ((rationalBands.zipIdx.map fun z => slot (z.1.x, z.1.y) z.1.coeff).sum) : Rat) : ℝ) =
      1 + ∑ k : Fin 7, pencilCost (weightBand k) (centerBand k) := by
  change ((1 + (
    slot (884/1765, 585/1412) (639303529/1000000000) +
    (slot (48339/117940, -2975/5897) (80840917/125000000) +
    (slot (884/1765, 585/1412) (639303529/1000000000) +
    (slot (6643/53780, 1716/2689) (78207651/125000000) +
    (slot (1889667/3492820, -62920/174641) (159412323/250000000) +
    (slot (1889667/3492820, -62920/174641) (159412323/250000000) +
    (slot (6643/53780, 1716/2689) (78207651/125000000) + 0))))))) : Rat) : ℝ) = _
  simp only [Rat.cast_add, Rat.cast_one, add_zero, slot_cast,
    Fin.sum_univ_succ, Fin.sum_univ_zero, weightBand, centerBand, pointC,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat]

theorem verified_accepted_projection : AcceptedProjection := by
  let idx : Fin 504 := ⟨503, by decide⟩
  have hden : 0 < (originalRecipe idx).den := by
    have h := (KernelMatrix.allUpTo_spec _ _).mp all_recipe_den_pos 503 (by decide)
    simpa only [show (503 : Nat) < 504 by decide, ↓reduceDIte, decide_eq_true_eq] using h
  have hbind : binding 503 = true := all_recipe_bindings idx
  simp only [binding, show (503 : Nat) < 504 by decide, ↓reduceDIte, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq] at hbind
  have hcut : (originalRecipe idx).cut = 1 := hbind.1
  have hterms : readTerms (originalRecipe idx).terms (originalRecipe idx).den = lastTerms := hbind.2
  have hrat := rational_recipe_pos (originalRecipe idx) hden (all_submitted_posSemidef idx)
  rw [hterms] at hrat
  have hrat1 : (rationalMatrix 1 lastTerms).PosSemidef := by
    have h65 : 66 - (originalRecipe idx).cut = 66 - 1 := by rw [hcut]
    have hsub := hrat.submatrix (finCongr h65.symm)
    convert hsub using 1
    ext a b
    simp only [rationalMatrix, rationalEntry, Matrix.submatrix_apply, finCongr_apply,
      Fin.val_cast, hcut]
  let inc : Fin 65 → Fin 66 := fun i => (nzIndex i).val
  have hε : (0 : ℝ) < 1 / (2 : ℝ) ^ 50 := by positivity
  let X : Fin 7 → Matrix (Fin 65) (Fin 65) ℂ := fun k => (centerPencil k).submatrix inc inc
  let X₀ : Fin 7 → Matrix (Fin 65) (Fin 65) ℂ := fun k =>
    (weightBand k • frozenB k + phasePencil (frozenU k) (centerBand k)).submatrix inc inc
  let cost : Fin 7 → ℝ := fun k => pencilCost (weightBand k) (centerBand k)
  let D : Matrix (Fin 65) (Fin 65) ℂ := (7 / 2000 : ℝ) • (modeSelector activeMode).submatrix nzIndex nzIndex
  have hcost_nn : ∀ k : Fin 7, 0 ≤ cost k := fun k => by unfold cost pencilCost; positivity
  have herr_nn : 0 ≤ (1 + ∑ k : Fin 7, cost k) * (1 / (2 : ℝ) ^ 50) := by
    have : 0 ≤ ∑ k : Fin 7, cost k := Finset.sum_nonneg (fun k _ => hcost_nn k)
    positivity
  have hpsd65 : ((actualM.submatrix inc inc + ∑ k : Fin 7, X k) - D).PosSemidef := by
    apply subtract_rounded_packet (ι := Fin 65) (κ := Fin 7) hε
      (actualM.submatrix inc inc) (frozenM.submatrix inc inc) X X₀ cost D
    · intro i j; exact actual_M_enclosure (inc i) (inc j)
    · intro k i j
      exact rounded_slot hε.le (actualB (bandIndex k)) (frozenB k) (actualU (bandIndex k)) (frozenU k)
        (weightBand k) (centerBand k)
        (fun p q => (actual_B_enclosure k p q).le)
        (fun p q => (actual_U_enclosure k p q).le) (inc i) (inc j)
    · exact hcost_nn
    · have hM : (actualM.submatrix inc inc).IsHermitian := actualM_isHermitian.submatrix inc
      have hX : (∑ k : Fin 7, X k).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
        apply Finset.sum_congr rfl; intro k _
        have hk : (centerPencil k).IsHermitian :=
          ((actualB_isHermitian _).smul (by simp [IsSelfAdjoint])).add
            (phasePencil_isHermitian _ _)
        exact (hk.submatrix inc).eq
      have hD : D.IsHermitian := by
        have hsel : (modeSelector activeMode).IsHermitian := by
          rw [Matrix.IsHermitian, modeSelector, Matrix.conjTranspose_sum]
          apply Finset.sum_congr rfl; intro k _
          ext a b; simp only [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
          split_ifs <;> simp
        exact (hsel.submatrix nzIndex).smul (by simp [IsSelfAdjoint])
      exact (hM.add hX).sub hD
    · have hpad : (((1 + ∑ k : Fin 7, cost k) * (1 / (2 : ℝ) ^ 50)) • (1 : Matrix (Fin 65) (Fin 65) ℂ)).PosSemidef :=
        Matrix.PosSemidef.one.smul herr_nn
      convert hrat1.add hpad using 1
      unfold lastTerms
      rw [rationalMatrix_append, rationalMatrix_append, rationalMatrix_cut1_submatrix,
        rationalMatrix_cut1_submatrix, rationalMatrix_main, last_modes_eq,
        rationalMatrix_cons, rationalMatrix_identity, rationalMatrix_head]
      have hsub_sum : (∑ k : Fin 7, (weightBand k • frozenB k + phasePencil (frozenU k) (centerBand k))).submatrix inc inc =
          ∑ k : Fin 7, X₀ k := by
        ext i j; simp [X₀, Matrix.submatrix_apply, Matrix.sum_apply]
      have hsub_eq : (frozenM.submatrix (fun i : Fin 65 => ⟨i.val + 1, by omega⟩) (fun j : Fin 65 => ⟨j.val + 1, by omega⟩)) =
          frozenM.submatrix inc inc := rfl
      have hsub_eq2 : (∑ k : Fin 7, (weightBand k • frozenB k + phasePencil (frozenU k) (centerBand k))).submatrix
          (fun i : Fin 65 => ⟨i.val + 1, by omega⟩) (fun j : Fin 65 => ⟨j.val + 1, by omega⟩) =
          ∑ k : Fin 7, X₀ k := hsub_sum
      rw [hsub_eq, hsub_eq2]
      ext i j
      simp only [Fintype.card_fin, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.smul_apply, Complex.real_smul, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat,
        last_err_eq, D, cost]
      push_cast
      ring
  have hsub := hpsd65.submatrix nzEquiv.symm
  unfold AcceptedProjection
  convert hsub using 1
  ext i j
  have hi : nzIndex (nzEquiv.symm i) = i := nzEquiv.apply_symm_apply i
  have hj : nzIndex (nzEquiv.symm j) = j := nzEquiv.apply_symm_apply j
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, X, D, inc, hi, hj]

theorem verified_phase_alternative :
    ∀ u : Fin 66 → ℂ, (∀ i, ‖u i‖ = 1) → u 1 = 1 → u 2 = 1 → FrozenPhaseAlternative u :=
  fun u hu _ _ => complete_phase_alternative verified_ZInvariant all_original_cubes_dir0
    verified_accepted_rows verified_accepted_projection u hu

#print axioms verified_accepted_rows
#print axioms verified_accepted_projection
#print axioms verified_phase_alternative
end BidiscBohr.Certificate.Frozen
