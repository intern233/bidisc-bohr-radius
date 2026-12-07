import ConeHilbert
import VonNeumann
noncomputable section
open scoped Topology ComplexConjugate
namespace Bidisc.FiniteAgler
universe u

/-- Bidisc polynomial inequality for commuting contractions, stated in its vector form. -/
def PolynomialInequality : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S T : E →L[ℂ] E), ‖S‖ ≤ 1 → ‖T‖ ≤ 1 → Commute S T →
    ∀ (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ),
      (∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → ‖∑ i ∈ s, c i * (z^i.1*w^i.2)‖ ≤ 1) →
      ∀ x : E, ‖∑ i ∈ s, c i • ((S^i.1) ((T^i.2) x))‖ ≤ ‖x‖

/-- Type copy of the nodal function space carrying the separating Hilbert norm. -/
def Nodal (ι : Type u) : Type u := ι → ℂ
instance {ι : Type u} : CommRing (Nodal ι) := inferInstanceAs (CommRing (ι → ℂ))
instance {ι : Type u} : Algebra ℂ (Nodal ι) := inferInstanceAs (Algebra ℂ (ι → ℂ))
instance {ι : Type u} [Fintype ι] : FiniteDimensional ℂ (Nodal ι) := inferInstanceAs (FiniteDimensional ℂ (ι → ℂ))

/-- Finite Agler interpolation for every polynomial bounded by one on the torus,
    from the two-contraction polynomial inequality. -/
theorem finite_polynomial_of_inequality (hVN : PolynomialInequality.{u})
    {ι : Type u} [Fintype ι] [DecidableEq ι] {z w : ι → ℂ}
    (hz : ∀ i, ‖z i‖ < 1) (hw : ∀ i, ‖w i‖ < 1)
    (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ)
    (hb : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ = 1 → ‖∑ i ∈ s, c i * (a^i.1*b^i.2)‖ ≤ 1) :
    rankOne 1 - rankOne (fun j => ∑ i ∈ s, c i * ((z j)^i.1*(w j)^i.2)) ∈ cone z w := by
  classical
  by_contra hbad
  let f (j : ι) := ∑ i ∈ s, c i * ((z j)^i.1*(w j)^i.2)
  obtain ⟨C,hstrict,hcontr⟩ := hilbert_counterexample hz hw hbad
  letI : InnerProductSpace.Core ℂ (Nodal ι) := C
  letI : NormedAddCommGroup (Nodal ι) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ (Nodal ι) := InnerProductSpace.ofCore _
  letI : CompleteSpace (Nodal ι) := FiniteDimensional.complete ℂ _
  have hnorm (v : Nodal ι) : ‖v‖ = √((C.inner v v).re) := rfl
  have hzv (v : Nodal ι) : ‖(show Nodal ι from z)*v‖ ≤ ‖v‖ := by
    rw [hnorm,hnorm]; exact Real.sqrt_le_sqrt (hcontr v).1
  have hwv (v : Nodal ι) : ‖(show Nodal ι from w)*v‖ ≤ ‖v‖ := by
    rw [hnorm,hnorm]; exact Real.sqrt_le_sqrt (hcontr v).2
  let mult (u : Nodal ι) : Nodal ι →L[ℂ] Nodal ι :=
    LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := Nodal ι) (F' := Nodal ι) (LinearMap.mulLeft ℂ u)
  let S := mult z
  let T := mult w
  have hs : ‖S‖ ≤ 1 := by
    apply S.opNorm_le_bound zero_le_one
    intro v; rw [one_mul]; exact hzv v
  have ht : ‖T‖ ≤ 1 := by
    apply T.opNorm_le_bound zero_le_one
    intro v; rw [one_mul]; exact hwv v
  have hcomm : Commute S T := by
    ext1 v
    change (show Nodal ι from z) * ((show Nodal ι from w)*v) = (show Nodal ι from w) * ((show Nodal ι from z)*v)
    rw [mul_left_comm]
  have hp (U : (Nodal ι) →L[ℂ] (Nodal ι)) (u : Nodal ι) (hU : ∀ v, U v = u*v) (k : ℕ) (v : Nodal ι) :
      (U^k) v = u^k*v := by
    induction k generalizing v with
    | zero => simp
    | succ k ih => rw [pow_succ,pow_succ]; change (U^k) (U v) = _; rw [ih,hU,mul_assoc]
  have hval : (∑ i ∈ s, c i • ((S^i.1) ((T^i.2) (1:Nodal ι)))) = f := by
    change (∑ i ∈ s, c i • ((S^i.1) ((T^i.2) (1:Nodal ι)))) = (show Nodal ι from f)
    simp only [hp S z (fun _ => rfl),hp T w (fun _ => rfl),mul_one]
    change (∑ i ∈ s, c i • (z^i.1 * w^i.2) : ι → ℂ) = f
    funext j; simp [f,Finset.sum_apply]
  have hfinal := hVN S T hs ht hcomm s c hb (1 : Nodal ι)
  rw [hval] at hfinal
  have hlt : ‖(1:Nodal ι)‖ < ‖(show Nodal ι from f)‖ := by
    rw [hnorm,hnorm]
    exact Real.sqrt_lt_sqrt (C.re_inner_nonneg 1) hstrict
  exact (not_lt_of_ge hfinal) hlt

/-- Andô's theorem supplies the universal vector polynomial inequality. -/
theorem polynomial_inequality : PolynomialInequality.{u} := by
  intro E _ _ _ S T hs ht hc s c hb x
  simpa only [one_mul] using Bidisc.Proof.von_neumann_pair_contractions S T hs ht hc s c 1 zero_le_one hb x

/-- Every unit-torus contractive polynomial has the finite Agler decomposition. -/
theorem finite_polynomial {ι : Type u} [Fintype ι] [DecidableEq ι] {z w : ι → ℂ}
    (hz : ∀ i, ‖z i‖ < 1) (hw : ∀ i, ‖w i‖ < 1)
    (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ)
    (hb : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ = 1 → ‖∑ i ∈ s, c i * (a^i.1*b^i.2)‖ ≤ 1) :
    rankOne 1 - rankOne (fun j => ∑ i ∈ s, c i * ((z j)^i.1*(w j)^i.2)) ∈ cone z w :=
  finite_polynomial_of_inequality polynomial_inequality hz hw s c hb

#print axioms finite_polynomial
end Bidisc.FiniteAgler
