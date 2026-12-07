import NormalizedFinite
import HermitianCertificate

open Matrix Finset
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate
open Bidisc.CoeffGram Optim.BohrRadius PositiveReal
noncomputable section

abbrev M66 := Matrix (Fin 66) (Fin 66) ℂ
def hotIndex (k : Fin 63) : Fin 66 := ⟨k.val+3,by omega⟩
def lowIndex (i : Fin 66) : Prop := i=1 ∨ i=2
instance (i : Fin 66) : Decidable (lowIndex i) := inferInstanceAs (Decidable (i=1 ∨ i=2))

/-- The radius and objective bound in the submitted degree-ten certificate. -/
def packetRad (i : Fin 66) : ℝ := (4192/13843:ℝ)^((monomial i).1+(monomial i).2)
def packetB : ℝ := 140734806867031/140737488355328

/-- The actual source normalization overwrites the z₀ border. This definition
accepts the unchanged interior complex table. -/
def baseColumn (rad : Fin 66 → ℝ) (B : ℝ) (i : Fin 66) : ℂ :=
  if i=0 then -(B:ℂ)/2 else if lowIndex i then (rad i:ℂ)/2 else 0
def borderBase (A : M66) (rad : Fin 66 → ℝ) (B : ℝ) : M66 := fun i j =>
  if j=0 then baseColumn rad B i else if i=0 then conj (baseColumn rad B j) else A i j
/-- Zₘ has zero first row and the single entry 1/2 in its indexed first column. -/
def borderMode (A : M66) (k : Fin 63) : M66 := fun i j =>
  if i=0 then 0 else if j=0 then (if i=hotIndex k then 1/2 else 0) else A i j

def shiftLin (T : M66) : M66 →ₗ[ℂ] M66 where
  toFun Z := shiftDual T Z
  map_add' Z W := by simp only [shiftDual,Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' x Z := by simp only [shiftDual,mul_smul_comm,smul_mul_assoc,smul_sub,RingHom.id_apply]

theorem shiftLin_adj (T Z : M66) : shiftLin T Z.conjTranspose=(shiftLin T Z).conjTranspose := by
  simp [shiftLin,shiftDual,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.mul_assoc]

def weighted (rad : Fin 66 → ℝ) (A : Fin 63 → M66) (k : Fin 63) : M66 :=
  (rad (hotIndex k) : ℂ) • borderMode (A k) k
def phaseDual (Z₀ : M66) (Z : Fin 63 → M66) (u : Fin 66 → ℂ) : M66 :=
  Z₀ + ∑ k, (u (hotIndex k) • Z k + star (u (hotIndex k)) • (Z k).conjTranspose)

theorem hot_sum (f : Fin 63 → ℂ) (i : Fin 66) :
    (∑ k, if i=hotIndex k then f k else 0) =
      if h : 3 ≤ i.val then f ⟨i.val-3,by omega⟩ else 0 := by
  split_ifs with h
  · let ix : Fin 63 := ⟨i.val-3,by omega⟩
    have he (k : Fin 63) : i=hotIndex k ↔ k=ix := by
      simp only [Fin.ext_iff,hotIndex,ix]; omega
    simp only [he,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rfl
  · have he (k : Fin 63) : i≠hotIndex k := by
      intro hx; have h' := congrArg Fin.val hx; dsimp [hotIndex] at h'; omega
    simp [he]

theorem phaseDual_col (base : M66) (A : Fin 63 → M66) (u : Fin 66 → ℂ)
    (rad : Fin 66 → ℝ) (B : ℝ) (hu₁ : u 1=1) (hu₂ : u 2=1) (i : Fin 66) :
    phaseDual (borderBase base rad B) (weighted rad A) u i 0 =
      if i=0 then -(B:ℂ)/2 else (rad i:ℂ)*u i/2 := by
  have hv (k : Fin 63) : (u (hotIndex k) • weighted rad A k +
      star (u (hotIndex k)) • (weighted rad A k).conjTranspose) i 0 =
      if i=hotIndex k then (rad (hotIndex k):ℂ)*u (hotIndex k)/2 else 0 := by
    by_cases hi : i=0
    · have h0 : (0 : Fin 66)≠hotIndex k := by
        intro e; have h' := congrArg Fin.val e; dsimp [hotIndex] at h'; omega
      simp [hi,h0,weighted,borderMode,Matrix.conjTranspose_apply]
    · have hn : hotIndex k ≠ 0 := by
        intro e
        have h' := congrArg Fin.val e
        dsimp [hotIndex] at h'
        omega
      by_cases hk : i=hotIndex k <;> simp [weighted,borderMode,hi,hk,hn,Matrix.conjTranspose_apply] <;> ring
  simp only [phaseDual,Matrix.add_apply,Matrix.sum_apply,hv]
  rw [hot_sum]
  simp only [borderBase,baseColumn]
  by_cases hi : i=0
  · subst i; norm_num
  · by_cases hh : 3 ≤ i.val
    · have hl : ¬lowIndex i := by rintro (rfl|rfl) <;> norm_num at hh
      have he : hotIndex (⟨i.val-3,by omega⟩ : Fin 63) = i := by apply Fin.ext; dsimp [hotIndex];omega
      simp [hi,hl,hh,he]
    · have hl : lowIndex i := by
        have hi' : i.val≠0 := fun e => hi (Fin.val_eq_zero_iff.mp e)
        change i=1 ∨ i=2
        rcases (show i.val=1 ∨ i.val=2 by omega) with h|h
        · left; exact Fin.ext h
        · right; exact Fin.ext h
      have hu : u i=1 := by
        rcases hl with h|h
        · simpa only [h] using hu₁
        · simpa only [h] using hu₂
      simp [hi,hh,hl,hu]

theorem phaseDual_row (base : M66) (A : Fin 63 → M66) (u : Fin 66 → ℂ)
    (rad : Fin 66 → ℝ) (B : ℝ) (i : Fin 66) :
    phaseDual (borderBase base rad B) (weighted rad A) u 0 i =
      conj (phaseDual (borderBase base rad B) (weighted rad A) u i 0) := by
  have hb : borderBase base rad B 0 i = conj (borderBase base rad B i 0) := by
    have ht : (starRingEnd ℂ) (2:ℂ) = 2 := map_ofNat _ _
    by_cases hi : i=0 <;> simp [borderBase,baseColumn,hi,ht]
  simp only [phaseDual,Matrix.add_apply,Matrix.sum_apply,map_add,map_sum,hb]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp [Matrix.conjTranspose_apply,add_comm]

theorem phased_shift_positive (T Z₀ : M66) (Z P Q : Fin 63 → M66) (u : Fin 66 → ℂ)
    (hu : ∀ i, ‖u i‖=1) (hres : (shiftDual T Z₀-∑ k,(P k+Q k)).PosSemidef)
    (hc : ∀ k, (Matrix.fromBlocks (P k) (shiftDual T (Z k))
      (shiftDual T (Z k)).conjTranspose (Q k)).PosSemidef) :
    (shiftDual T (phaseDual Z₀ Z u)).PosSemidef := by
  change (shiftLin T (phaseDual Z₀ Z u)).PosSemidef
  simp only [phaseDual,map_add,map_sum,map_smul,shiftLin_adj]
  apply sum_of_phase_blocks (fun k => u (hotIndex k)) _ hres hc
  intro k
  rw [Complex.star_def,mul_comm,Complex.mul_conj,← Complex.sq_norm,hu,one_pow,Complex.ofReal_one]

/-- The precise finite inequality implied by the two residual matrices and
the original 63 blocks in each variable direction, for every normalized
positive-real bidisc function with the indicated Taylor coefficients. -/
theorem degree_ten_bound_of_128_blocks {H : ℂ × ℂ → ℂ} {a : ℕ → ℕ → ℂ}
    (hH : Normalized H) (ha : HasBidiscCoefficients H a)
    (base : M66) (A : Fin 63 → M66) (P Q : Bool → Fin 63 → M66)
    (hres : ∀ b, (shiftDual (J b) (borderBase base packetRad packetB) -
      ∑ k,(P b k+Q b k)).PosSemidef)
    (hc : ∀ b k, (Matrix.fromBlocks (P b k) (shiftDual (J b) (weighted packetRad A k))
      (shiftDual (J b) (weighted packetRad A k)).conjTranspose (Q b k)).PosSemidef) :
    (∑ i : Fin 66, if i=0 then 0 else packetRad i * ‖a (monomial i).1 (monomial i).2‖) ≤ packetB := by
  apply bound_of_dual hH ha
  intro u hu hu₁ hu₂
  exact ⟨_,phased_shift_positive _ _ _ _ _ _ hu (hres true) (hc true),
    phased_shift_positive _ _ _ _ _ _ hu (hres false) (hc false),
    phaseDual_row _ _ _ _ _, phaseDual_col _ _ _ _ _ hu₁ hu₂⟩

#print axioms degree_ten_bound_of_128_blocks
end
end BidiscBohr.Certificate
