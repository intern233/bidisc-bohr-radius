import ADMirrorBase
namespace Bohr135.Axis.Raw.Difference
/-- The single mirror theorem is supplied by the analytic assembly. This lets
all hundreds of finite arithmetic modules compile with Lean's core alone. -/
def SymmetryRule : Prop := ∀ {w : Witness},
  (∀ d, d<11 → mirrors w d=true) →
  (∀ c, c<2 → ∀ d, d<10 → bandM w c d=true) →
  ∀ c, c<4 → ∀ d, d<10 → bandM w c d=true

theorem both_channels {P : Nat → Prop} (h0 : P 0) (h1 : P 1) : ∀ c, c<2 → P c := by
  intro c h
  match c with
  | 0 => exact h0
  | 1 => exact h1
  | _+2 => omega
end Bohr135.Axis.Raw.Difference
