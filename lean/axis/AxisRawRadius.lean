import AxisStatsSound
namespace Bohr135.Axis.Input
@[simp] theorem ofRadius : ofI Raw.radiusBox=radiusBox := rfl
@[simp] theorem ofPow (n : ℕ) : ofI (Raw.radiusPow n)=radiusPow n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Raw.radiusPow,radiusPow,ih]
@[simp] theorem ofTail : ofI Raw.tailBox=tailBox := rfl

end Bohr135.Axis.Input
