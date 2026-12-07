import PhaseRawRecipe
import WholeGramSound
import WholeWordDecode
open scoped BigOperators ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.FrozenPhase
open KernelMatrix

def sourceEval (r : Recipe) (x y : ℤ) (t : Term) : ℤ :=
    gridEval x y (fun i j : Fin (dim r) => realBasis r.cut r.doubled t.imag t.basis i j)

def termSum (ts : List Term) (f : Term → ℤ) : ℤ :=
    (ts.map (fun t => t.weight*f t)).sum

theorem source_pencil_evaluation (r : Recipe) (x y : ℤ) :
    gridEval x y (restrict (dim r) (originalPhaseInteger r)) =
      termSum r.terms (sourceEval r x y) := by
  let basis := fun t : Term => fun i j : Fin (dim r) => realBasis r.cut r.doubled t.imag t.basis i j
  have he (ts : List Term) :
      gridEval x y (fun i j : Fin (dim r) => termSum ts (fun t => basis t i j)) =
      termSum ts (fun t => gridEval x y (basis t)) := by
    induction ts with
    | nil => simp [termSum,gridEval,axisEval]
    | cons t ts ih =>
      simp only [termSum,List.map_cons,List.sum_cons] at ih ⊢
      simp only [gridEval,axisEval_add,axisEval_mul] at ih ⊢
      rw [ih]
  exact he r.terms

/-- Matching one (strictly separated) integer polynomial evaluation with the
published phase pencil identifies every coefficient of the realified matrix. -/
theorem source_matrix_eq_of_eval (r : Recipe) (x y : ℕ) (z : ℕ) (o : ℤ)
    (hy : 0<y) (hxy : y^(dim r)≤x) (hz : z<x^(dim r))
    (hrow : ∀ i : Fin (dim r), ndigit x z i < y^(dim r))
    (hsize : ∀ i j, |wholeTable x y z o (dim r) i j - originalPhaseInteger r i j| < (y:ℤ))
    (hraw : ((z:ℤ)-o*geo y (dim r)*geo x (dim r)) =
      termSum r.terms (sourceEval r x y)) :
    wholeTable x y z o (dim r) = restrict (dim r) (originalPhaseInteger r) := by
  let A := wholeTable x y z o (dim r)
  let D := restrict (dim r) (originalPhaseInteger r)
  have he : gridEval (x:ℤ) (y:ℤ) (fun i j => A i j-D i j)=0 := by
    simp only [gridEval,axisEval_sub]
    change gridEval (x:ℤ) (y:ℤ) A-gridEval (x:ℤ) (y:ℤ) D=0
    rw [show gridEval (x:ℤ) (y:ℤ) A = _ from gridEval_wholeTable x y z o _ hz hrow,
      show gridEval (x:ℤ) (y:ℤ) D = _ from source_pencil_evaluation r _ _,hraw,sub_self]
  ext i j
  exact sub_eq_zero.mp (gridEval_injective_zero (x:ℤ) (y:ℤ) (by exact_mod_cast hy)
    (by exact_mod_cast hxy) _ hsize he i j)

theorem decode_bound (rows : Array Nat) (k i j : ℕ) :
    |decode rows (k+1) i j| ≤ (2:ℤ)^k := by
  have h := Nat.mod_lt ((rows[i]?.getD 0) >>> ((k+1)*j)) (by positivity : 0<2^(k+1))
  rw [pow_succ] at h
  simp only [decode,Nat.add_sub_cancel,Int.ofNat_eq_natCast]
  apply abs_le.mpr
  constructor
  · linarith [show 0≤(((rows[i]?.getD 0 >>> ((k+1)*j)) % 2^(k+1) : ℕ):ℤ) by positivity]
  · have bnd : (((rows[i]?.getD 0 >>> ((k+1)*j)) % 2^(k+1) :ℕ):ℤ) ≤ (2:ℤ)^k+2^k := by
      exact_mod_cast (by omega : ((rows[i]?.getD 0 >>> ((k+1)*j)) % 2^(k+1) :ℕ) ≤ 2^k+2^k)
    linarith

def basisBound : Basis → ℤ
  | .main => 2^41
  | .band _ => 2^46
  | .sym _ | .skew _ => 2^47
  | .identity | .initial | .head => 1
  | .observationReal => 10002
  | .observationImag => 4900

theorem boundedB (k : Fin 7) (i j : Nat) : |dyadicB k i j|≤(2:ℤ)^46 := by
  unfold dyadicB
  split_ifs
  · exact (decode_bound b3DataRows 46 i j)
  · exact (decode_bound b4DataRows 46 i j)
  · exact (decode_bound b5DataRows 46 i j)
  · exact (decode_bound b6DataRows 44 i j).trans (by norm_num)
  · exact (decode_bound b7DataRows 45 i j).trans (by norm_num)
  · exact (decode_bound b8DataRows 45 i j).trans (by norm_num)
  · exact (decode_bound b9DataRows 45 i j).trans (by norm_num)

theorem boundedU (k : Fin 7) (i j : Nat) : |dyadicU k i j|≤(2:ℤ)^46 := by
  unfold dyadicU
  split_ifs
  · exact (decode_bound u3DataRows 46 i j)
  · exact (decode_bound u4DataRows 46 i j)
  · exact (decode_bound u5DataRows 46 i j)
  · exact (decode_bound u6DataRows 44 i j).trans (by norm_num)
  · exact (decode_bound u7DataRows 44 i j).trans (by norm_num)
  · exact (decode_bound u8DataRows 44 i j).trans (by norm_num)
  · exact (decode_bound u9DataRows 44 i j).trans (by norm_num)

theorem basis_bound (t : Basis) (i j : Nat) : |basisEntry t i j|≤basisBound t := by
  cases t with
  | main => exact decode_bound _ 41 _ _
  | band k => exact boundedB k i j
  | sym k =>
    exact (abs_add_le _ _).trans ((add_le_add (boundedU k i j) (boundedU k j i)).trans (by norm_num [basisBound]))
  | skew k =>
    have h := abs_add_le (dyadicU k i j) (-dyadicU k j i)
    simp only [abs_neg,←sub_eq_add_neg] at h
    exact h.trans ((add_le_add (boundedU k i j) (boundedU k j i)).trans (by norm_num [basisBound]))
  | identity | initial | head => simp only [basisBound,basisEntry]; split <;> norm_num
  | observationReal | observationImag =>
    simp only [basisBound,basisEntry]; split <;> norm_num

theorem basis_bound_nonneg (t : Basis) : 0≤basisBound t :=
    (abs_nonneg _).trans (basis_bound t 0 0)

theorem realBasis_bound (cut : Nat) (doubled imag : Bool) (t : Basis) (i j : Nat) :
    |realBasis cut doubled imag t i j|≤basisBound t := by
  cases doubled <;> cases imag <;> by_cases hi : i<66-cut <;> by_cases hj : j<66-cut <;>
    simp [realBasis,hi,hj] <;> first | exact basis_bound _ _ _ | exact basis_bound_nonneg _


def recipeBound (ts : List Term) : ℤ := (ts.map fun t => |t.weight| * basisBound t.basis).sum

theorem recipe_bound (r : Recipe) (i j : Nat) : |originalPhaseInteger r i j|≤recipeBound r.terms := by
  let f := fun t : Term => realBasis r.cut r.doubled t.imag t.basis i j
  have h (ts : List Term) : |termSum ts f|≤recipeBound ts := by
    induction ts with
    | nil => simp [termSum,recipeBound]
    | cons t ts ih =>
      simp only [termSum,List.map_cons,List.sum_cons,recipeBound] at ih ⊢
      exact (abs_add_le _ _).trans (add_le_add (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (realBasis_bound _ _ _ _ _ _) (abs_nonneg _)) ih)
  exact h r.terms

end BidiscBohr.Certificate.FrozenPhase
