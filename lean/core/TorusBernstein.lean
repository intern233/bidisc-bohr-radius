import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Matrix Finset
open scoped ComplexOrder ComplexConjugate BigOperators
namespace BidiscBohr.TorusCertificate
abbrev M := Matrix (Fin 2) (Fin 2) ℂ

structure Control where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

noncomputable def Control.matrix (p : Control) : M :=
  !![(p.a:ℂ), (p.c:ℂ)+(p.d:ℂ)*Complex.I;
     (p.c:ℂ)-(p.d:ℂ)*Complex.I,(p.b:ℂ)]

def Control.valid (p : Control) : Bool :=
  decide (0 < p.a ∧ p.c^2+p.d^2 ≤ p.a*p.b)

theorem Control.psd {p : Control} (hv : p.valid = true) : p.matrix.PosSemidef := by
  have h : 0<p.a ∧ p.c^2+p.d^2≤p.a*p.b := of_decide_eq_true hv
  let a := (p.a:ℝ)
  let b := (p.b:ℝ)
  let c := (p.c:ℝ)
  let d := (p.d:ℝ)
  let z : ℂ := (c:ℂ)+(d:ℂ)*Complex.I
  let e := a*b-(c^2+d^2)
  have ha : 0<a := by dsimp [a]; exact_mod_cast h.1
  have he : 0≤e := sub_nonneg.mpr (by dsimp [a,b,c,d]; exact_mod_cast h.2)
  let v : Fin 2 → ℂ := ![(a:ℂ),conj z]
  let diag : Fin 2 → ℂ := ![0,(e:ℂ)]
  have hp := (Matrix.posSemidef_vecMulVec_self_star v).add (Matrix.PosSemidef.diagonal (d:=diag) (by
    intro i; fin_cases i; exact le_rfl; exact Complex.zero_le_real.mpr he))
  have hz : conj z = (c:ℂ)-(d:ℂ)*Complex.I := by
    simp only [z,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]; ring
  have hmat : a • p.matrix = Matrix.vecMulVec v (star v)+Matrix.diagonal diag := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Control.matrix,v,diag,Matrix.vecMulVec,Matrix.diagonal,Complex.real_smul,
        z,e,a,b,c,d,Complex.ext_iff,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
        Complex.sub_re,Complex.sub_im,sq] <;> push_cast <;> try constructor <;> try simp [Complex.mul_re, Complex.mul_im] <;> ring
    all_goals ring
  have hs := hp.smul (inv_pos.mpr ha).le
  rwa [← hmat,smul_smul,inv_mul_cancel₀ ha.ne',one_smul] at hs

def weight (n : ℕ) (u v : ℝ) (j : ℕ) := u^(n-j)*v^j

/-- Positive semidefiniteness of every control matrix certifies its full
product Bernstein rectangle by the nonnegative monomial expansion. -/
theorem rectangle_psd {m n : ℕ} (C : Fin (m+1) → Fin (n+1) → Control)
    (hc : ∀ i j, (C i j).valid = true) {u v x y : ℝ}
    (hu : 0≤u) (hv : 0≤v) (hx : 0≤x) (hy : 0≤y) :
    (∑ i : Fin (m+1), ∑ j : Fin (n+1), (weight m u v i * weight n x y j) • (C i j).matrix).PosSemidef := by
  open scoped MatrixOrder in
  rw [← Matrix.nonneg_iff_posSemidef]
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  apply Matrix.nonneg_iff_posSemidef.mpr
  exact (Control.psd (hc i j)).smul (by unfold weight; positivity)

#print axioms rectangle_psd
end BidiscBohr.TorusCertificate
