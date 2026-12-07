import ADDeferred
import ADDataRef

namespace Bohr135.Axis.Raw.Difference
structure DRow where
  lo       : Nat
  hi       : Nat
  gap      : Nat
  angle    : Nat
  matrix   : Nat
  nonlinear : Nat
deriving Inhabited

def DRow.Verified (r : DRow) : Prop :=
  SymmetryRule → 0<r.angle → ∃ (G : Grid) (w : Witness),
    Raw.Valid ⟨r.lo,r.hi⟩ G ∧ Checked ⟨r.lo,r.hi⟩ G w ∧ wt w CRef.tab ≤ (r.matrix:Int)

theorem DRow.easy {lo hi gap m n : Nat} : (DRow.mk lo hi gap 0 m n).Verified := by
  intro _ h
  exact False.elim (Nat.not_lt_zero 0 h)

theorem DRow.hard {r : DRow} {G : Grid} {w : Witness}
    (hg : Raw.Valid ⟨r.lo,r.hi⟩ G) (hw : Checked ⟨r.lo,r.hi⟩ G w)
    (hn : wt w CRef.tab ≤ (r.matrix:Int)) : r.Verified := fun _ _ => ⟨G,w,hg,hw,hn⟩

theorem DRow.deferred {r : DRow} {G : Grid} {w : Witness}
    (hg : Raw.Valid ⟨r.lo,r.hi⟩ G) (hw : SymmetryRule → Checked ⟨r.lo,r.hi⟩ G w)
    (hn : wt w CRef.tab ≤ (r.matrix:Int)) : r.Verified := fun rule _ => ⟨G,w,hg,hw rule,hn⟩

abbrev CertifiedRow := {r : DRow // r.Verified}
end Bohr135.Axis.Raw.Difference
