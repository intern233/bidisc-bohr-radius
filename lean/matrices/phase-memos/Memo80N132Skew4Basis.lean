import Memo80N132Skew4Checked
import PhaseMemoSound
namespace BidiscBohr.Certificate.FrozenPhase.Memo80N132Skew4
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
theorem from_dyadic_inputs : full=basisGrid 132 0 true true (.skew 4) ((2:Int)^10640) ((2:Int)^80) :=
  doubled_basis_memo 0 66 rfl 80 (.skew 4) true rows native full rows_checked folded block_value
end BidiscBohr.Certificate.FrozenPhase.Memo80N132Skew4
