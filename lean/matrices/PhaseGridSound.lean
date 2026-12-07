import PhaseSourceCore
import PhaseSourcePolynomial
open scoped BigOperators MatrixOrder ComplexOrder
namespace BidiscBohr.Certificate.FrozenPhase
open KernelMatrix
theorem axisEval_fin_table (y : ℤ) (n : ℕ) (f : Nat → Int) :
    axisEval y (fun j : Fin n => f j) = pack y f n 0 := by
  rw [pack_eq_sum,←Fin.sum_univ_eq_sum_range]
  simp [axisEval]
theorem sourceEval_eq_core (r : Recipe) (x y : ℤ) (t : Term) :
    sourceEval r x y t=basisGrid (dim r) r.cut r.doubled t.imag t.basis x y := by
  unfold sourceEval gridEval basisGrid
  simp only [axisEval_fin_table]
  exact axisEval_fin_table x (dim r) (fun i => pack y (realBasis r.cut r.doubled t.imag t.basis i) (dim r) 0)
theorem source_posDef_of_fingerprint (r : Recipe) (w : ℕ) (z : ℕ) (o : ℕ)
    (f : Basis → Bool → ℤ) (hz : z<(2^(w*(dim r+1)))^dim r)
    (hr : ∀ i : Fin (dim r), ndigit (2^(w*(dim r+1))) z i < (2^w)^dim r)
    (hd : ∀ i j : Fin (dim r), |wholeTable (2^(w*(dim r+1))) (2^w) z o (dim r) i j|≤(o:ℤ))
    (hc : (o:ℤ)+recipeBound r.terms < (2:ℤ)^w)
    (hs : ∀ t∈r.terms,f t.basis t.imag=basisGrid (dim r) r.cut r.doubled t.imag t.basis
      ((2:ℤ)^(w*(dim r+1))) ((2:ℤ)^w))
    (he : (z:ℤ) - (o:ℤ)*geo ((2:ℤ)^w) (dim r)*geo ((2:ℤ)^(w*(dim r+1))) (dim r) =
      evalCore r.terms f)
    (h : (complexify (wholeTable (2^(w*(dim r+1))) (2^w) z o (dim r))).PosDef) :
    (complexify (restrict (dim r) (originalPhaseInteger r))).PosDef := by
  have hx : (2^w)^dim r ≤ (2:ℕ)^(w*(dim r+1)) := by
    rw [pow_mul,pow_succ]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hii : ∀ i j : Fin (dim r), |wholeTable (2^(w*(dim r+1))) (2^w) z o (dim r) i j -
       originalPhaseInteger r i j| < ((2^w : ℕ):ℤ) := by
    intro i j
    have hb := abs_add_le (wholeTable (2^(w*(dim r+1))) (2^w) z o (dim r) i j) (-originalPhaseInteger r i j)
    rw [abs_neg,←sub_eq_add_neg] at hb
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact lt_of_le_of_lt (hb.trans (add_le_add (hd i j) (recipe_bound r i j))) hc
  have e : evalCore r.terms f=termSum r.terms (sourceEval r ((2:ℤ)^(w*(dim r+1))) ((2:ℤ)^w)) := by
    unfold evalCore termSum
    congr 1
    apply List.map_congr_left
    intro t ht
    rw [hs t ht,sourceEval_eq_core]
  have hsour := source_matrix_eq_of_eval r _ _ _ _ (by positivity : 0<(2:ℕ)^w) hx hz hr hii
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using he.trans e)
  rwa [←hsour]

end BidiscBohr.Certificate.FrozenPhase
