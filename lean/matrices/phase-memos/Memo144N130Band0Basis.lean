import Memo144N130Band0Checked
import PhaseMemoSound
namespace BidiscBohr.Certificate.FrozenPhase.Memo144N130Band0
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
theorem from_dyadic_inputs : full=basisGrid 130 1 true false (.band 0) ((2:Int)^18864) ((2:Int)^144) :=
  doubled_basis_memo 1 65 rfl 144 (.band 0) false rows native full rows_checked folded block_value
end BidiscBohr.Certificate.FrozenPhase.Memo144N130Band0
