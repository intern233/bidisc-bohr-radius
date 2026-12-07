import RawCubeIntegers

namespace BidiscBohr.Certificate.Frozen
open BidiscBohr.Certificate.KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem boundary_checked :
    allUpTo (fun j => decide (base 0 j = 0 ∧ base j 0 = 0)) 66 = true := rfl
theorem original_base_border {j : Nat} (hj : j<66) : base 0 j=0 ∧ base j 0=0 :=
  of_decide_eq_true ((allUpTo_spec _ _).mp boundary_checked j hj)
end BidiscBohr.Certificate.Frozen
