import RationalArcCover
import PhaseArcCertificate

namespace BidiscBohr.Certificate.ArcPacket

noncomputable def pointC (p : Point) : ℂ := ⟨p.1,p.2⟩

/-- Rotate a quadrant and optionally conjugate, as in the rational packet. -/
noncomputable def rotatePhase (a : Arc) : ℂ →ₗ[ℝ] ℂ where
  toFun z := ⟨if a.rotate then -z.im else z.re,
    if a.conjugate then -(if a.rotate then z.re else z.im) else (if a.rotate then z.re else z.im)⟩
  map_add' z w := by
    apply Complex.ext <;> cases a.rotate <;> cases a.conjugate <;> simp <;> ring
  map_smul' r z := by
    apply Complex.ext <;> cases a.rotate <;> cases a.conjugate <;>
      simp only [Bool.false_eq_true, if_true, if_false, Complex.smul_re,
        Complex.smul_im,RingHom.id_apply,smul_eq_mul,mul_neg]

theorem unit_cast (a : Arc) (t : Rat) :
    pointC (unit a t) = rotatePhase a (phasePoint (t:ℝ)) := by
  cases a with
  | mk l h q s =>
    cases q <;> cases s <;> apply Complex.ext <;>
      simp [pointC,unit,direction,rotatePhase,phasePoint]

theorem tangent_cast (a : Arc) :
    pointC (tangent a) = rotatePhase a (tangentVertex (a.lo:ℝ) (a.hi:ℝ)) := by
  cases a with
  | mk l h q s =>
    cases q <;> cases s <;> apply Complex.ext <;>
      simp [pointC,tangent,direction,rotatePhase,tangentVertex]

/-- The actual rational vertices stored for an arc bound all its real
half-angle parameters, with exactly the requested rotation and conjugation. -/
theorem arc_triangle (a : Arc) {t : ℝ} (ha : 0 ≤ (a.lo:ℝ)) (hab : (a.lo:ℝ) < a.hi)
    (hl : (a.lo:ℝ) ≤ t) (hh : t ≤ a.hi) :
    TriangleBlend (rotatePhase a (phasePoint t)) (pointC (unit a a.lo))
      (pointC (tangent a)) (pointC (unit a a.hi)) := by
  rw [unit_cast,tangent_cast,unit_cast]
  exact (phasePoint_between ha hab hl hh).linear_map (rotatePhase a)

/-- Lookup validity is inherited by every actual parameter in the source's
recursively bisected half-angle rectangles. Single-phase vertices use a
constant dummy second coordinate. -/
theorem checked_cover_real {V : Row → Prop} {row : Nat → Option Row}
    (hrecord : ∀ i v, row i = some v → V v)
    (obs : Bool) (m n : Nat) (P : ℝ → ℝ → Prop)
    (cellSound : ∀ a b : Arc, (∀ v ∈ expected obs m n a b, V v) →
      ∀ x y : ℝ, (a.lo:ℝ) ≤ x → x ≤ a.hi → (b.lo:ℝ) ≤ y → y ≤ b.hi → P x y)
    (tree : Tree) (a b : Arc) (check : checkTree row obs m n tree a b = true)
    (x y : ℝ) (hal : (a.lo:ℝ) ≤ x) (hah : x ≤ a.hi) (hbl : (b.lo:ℝ) ≤ y) (hbh : y ≤ b.hi) :
    P x y := by
  induction tree generalizing a b with
  | leaf ids =>
    exact cellSound a b (checkedTree_valid hrecord obs m n (.leaf ids) a b check) x y hal hah hbl hbh
  | first l r hl hr =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp check
    rcases le_total x (((a.lo+a.hi)/2:Rat):ℝ) with hx|hx
    · exact hl (firstHalf a) b h₁ hal hx hbl hbh
    · exact hr (secondHalf a) b h₂ hx hah hbl hbh
  | second l r hl hr =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp check
    rcases le_total y (((b.lo+b.hi)/2:Rat):ℝ) with hy|hy
    · exact hl a (firstHalf b) h₁ hal hah hbl hy
    · exact hr a (secondHalf b) h₂ hal hah hy hbh

end BidiscBohr.Certificate.ArcPacket
