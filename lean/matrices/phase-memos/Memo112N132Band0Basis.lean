import Memo112N132Band0Checked
import PhaseMemoSound
namespace BidiscBohr.Certificate.FrozenPhase.Memo112N132Band0
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
theorem from_dyadic_inputs : full=basisGrid 132 0 true false (.band 0) ((2:Int)^14896) ((2:Int)^112) :=
  doubled_basis_memo 0 66 rfl 112 (.band 0) false rows native full rows_checked folded block_value
end BidiscBohr.Certificate.FrozenPhase.Memo112N132Band0
