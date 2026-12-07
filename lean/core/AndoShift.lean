import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Square-summable block sequences and the two-step shift in Andô's construction. -/
noncomputable section
namespace Bidisc.AndoShift
open scoped ENNReal InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E]

abbrev Pair (E : Type*) := WithLp 2 (E × E)
abbrev Tail (E : Type*) [NormedAddCommGroup E] := lp (fun _ : ℕ => Pair E) 2

/-- Insert a half-block into the stream of pairs. -/
def shiftFn (v : E) (f : ℕ → Pair E) : ℕ → Pair E
  | 0 => WithLp.toLp 2 (v, (f 0).fst)
  | n+1 => WithLp.toLp 2 ((f n).snd, (f (n + 1)).fst)

private theorem sum_norm_sq (f : Tail E) : HasSum (fun i => ‖f i‖ ^ 2) (‖f‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) f

private theorem sum_shiftFn (v : E) (f : Tail E) :
    HasSum (fun n => ‖shiftFn v f n‖ ^ 2) (‖v‖ ^ 2 + ‖f‖ ^ 2) := by
  let p (n : ℕ) := ‖(f n).fst‖ ^ 2
  let q (n : ℕ) := ‖(f n).snd‖ ^ 2
  have hp : Summable p := .of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_right (sq_nonneg _)) (sum_norm_sq f).summable
  have hq : Summable q := .of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_left (sq_nonneg _)) (sum_norm_sq f).summable
  have hnorm : (∑' n, p n) + (∑' n, q n) = ‖f‖ ^ 2 := by
    apply (hp.hasSum.add hq.hasSum).unique
    simpa only [p,q,← WithLp.prod_norm_sq_eq_of_L2] using sum_norm_sq f
  let b : ℕ → ℝ := Nat.rec (‖v‖ ^ 2) (fun n _ => q n)
  have hb : HasSum b (‖v‖ ^ 2 + ∑' n, q n) := by
    have htail : HasSum (fun n => b (n + 1)) (∑' n, q n) := hq.hasSum
    simpa [b, add_comm] using (hasSum_nat_add_iff 1).mp htail
  have hval : ∀ n, b n + p n = ‖shiftFn v f n‖ ^ 2 := by
    intro n
    cases n <;> simp [shiftFn,b,p,q,WithLp.prod_norm_sq_eq_of_L2]
  rw [show (fun n => ‖shiftFn v f n‖ ^ 2) = (fun n => b n + p n) from funext (fun n => (hval n).symm)]
  convert hb.add hp.hasSum using 1
  linarith

/-- The shift is defined on square-summable streams, including the boundary
block. -/
def shift (v : E) (f : Tail E) : Tail E :=
  ⟨shiftFn v f, memℓp_gen (by simpa using (sum_shiftFn v f).summable)⟩

theorem shift_energy (v : E) (f : Tail E) : ‖shift v f‖ ^ 2 = ‖v‖ ^ 2 + ‖f‖ ^ 2 :=
  (sum_norm_sq (shift v f)).unique (sum_shiftFn v f)

theorem shift_shift_zero (a b : E) (f : Tail E) :
    (shift a (shift b f)) 0 = WithLp.toLp 2 (a,b) := rfl

theorem shift_shift_succ (a b : E) (f : Tail E) (n : ℕ) :
    (shift a (shift b f)) (n+1) = f n := by
  cases n <;> rfl

variable [InnerProductSpace ℂ E]

/-- Apply a fixed block unitary at every site of a square-summable stream. -/
private def mapTail (e : Pair E ≃ₗᵢ[ℂ] Pair E) (f : Tail E) : Tail E :=
  ⟨fun i => e (f i), memℓp_gen (by simpa using (sum_norm_sq f).summable)⟩

def pointwise (e : Pair E ≃ₗᵢ[ℂ] Pair E) : Tail E ≃ₗᵢ[ℂ] Tail E where
  toFun := mapTail e
  invFun := mapTail e.symm
  left_inv f := by ext i; exact e.symm_apply_apply _
  right_inv f := by ext i; exact e.apply_symm_apply _
  map_add' f g := by ext i; exact map_add e _ _
  map_smul' r f := by ext i; exact map_smul e _ _
  norm_map' f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    apply (sum_norm_sq (mapTail e f)).unique
    convert sum_norm_sq f using 1
    ext i
    exact congrArg (· ^ 2) (e.norm_map (f i))

/-- A single Schaeffer half-step, with arbitrary external and defect spaces. -/
def halfStep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (D : H →L[ℂ] E) (hd : ∀ x, ‖T x‖ ^ 2 + ‖D x‖ ^ 2 = ‖x‖ ^ 2) :
    WithLp 2 (H × Tail E) →ₗᵢ[ℂ] WithLp 2 (H × Tail E) where
  toFun x := WithLp.toLp 2 (T x.fst, shift (D x.fst) x.snd)
  map_add' x y := by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · exact map_add T _ _
    · apply lp.ext
      funext n
      cases n <;> simp [shift, shiftFn] <;> rfl
  map_smul' r x := by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · exact map_smul T _ _
    · apply lp.ext
      funext n
      cases n <;> simp [shift, shiftFn, lp.coeFn_smul] <;> rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖T x.fst‖ ^ 2 + ‖shift (D x.fst) x.snd‖ ^ 2 = _
    rw [shift_energy, ← add_assoc, hd]

abbrev State (H E : Type*) [NormedAddCommGroup E] := WithLp 2 (H × Tail E)

/-- The conjugated half-steps commute provided the block unitary identifies
the two defect pairs. Their first coordinates are the original contractions. -/
theorem commuting_dilation_from_blocks {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S T : H →L[ℂ] H) (ds dt : H →L[ℂ] E)
    (hs : ∀ x, ‖S x‖^2 + ‖ds x‖^2 = ‖x‖^2)
    (ht : ∀ x, ‖T x‖^2 + ‖dt x‖^2 = ‖x‖^2)
    (hst : Commute S T) (e : Pair E ≃ₗᵢ[ℂ] Pair E)
    (he : ∀ x, e (WithLp.toLp 2 (ds (T x),dt x)) = WithLp.toLp 2 (dt (S x),ds x)) :
    ∃ V₁ V₂ : State H E →ₗᵢ[ℂ] State H E,
      (∀ x, V₁ (V₂ x) = V₂ (V₁ x)) ∧
      (∀ x, (V₁ x).fst = S x.fst) ∧ (∀ x, (V₂ x).fst = T x.fst) := by
  let W₁ := halfStep S ds hs
  let W₂ := halfStep T dt ht
  let L := (LinearIsometryEquiv.refl ℂ H).withLpProdCongr 2 (pointwise e)
  have conjugate (x : State H E) : L (W₁ (W₂ x)) = W₂ (W₁ (L x)) := by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · exact DFunLike.congr_fun hst.eq _
    · apply lp.ext
      funext n
      change e (shift (ds (T x.fst)) (shift (dt x.fst) x.snd) n) =
        shift (dt (S x.fst)) (shift (ds x.fst) (pointwise e x.snd)) n
      cases n with
      | zero => exact he x.fst
      | succ n => rw [shift_shift_succ, shift_shift_succ]; rfl
  refine ⟨L.toLinearIsometry.comp W₁, W₂.comp L.symm.toLinearIsometry, ?_, fun _ => rfl, fun _ => rfl⟩
  intro x
  change L (W₁ (W₂ (L.symm x))) = W₂ (L.symm (L (W₁ x)))
  rw [conjugate, L.apply_symm_apply, L.symm_apply_apply]

end Bidisc.AndoShift
#print axioms Bidisc.AndoShift.shift_energy

#print axioms Bidisc.AndoShift.commuting_dilation_from_blocks
