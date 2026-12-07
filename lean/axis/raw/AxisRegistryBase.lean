import AxisRawRefStats
namespace Bohr135.Axis.Raw

structure Entry where
  lo : Nat
  hi : Nat
  gapLo : Nat
  angleLo : Nat
  matrixHi : Nat
  nonlinearHi : Nat
  grid : Grid
  stats : LayerStats
  deriving Inhabited

def Entry.Verified (e : Entry) : Prop :=
  Valid ⟨e.lo,e.hi⟩ e.grid ∧
  checkStats ⟨e.lo,e.hi⟩ e.grid e.stats ∧
  (e.gapLo:Int) ≤ gap refStats e.stats ∧
  (0<e.angleLo → nonlinear e.stats ≤ (e.nonlinearHi:Int))

abbrev VerifiedEntry := { e : Entry // e.Verified }
end Bohr135.Axis.Raw
