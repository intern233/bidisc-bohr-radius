import Memo80N66Sym1Checked
import PhaseMemoSound
namespace BidiscBohr.Certificate.FrozenPhase.Memo80N66Sym1
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
theorem from_dyadic_inputs : full=basisGrid 66 0 false false (.sym 1) ((2:Int)^5360) ((2:Int)^80) :=
  real_basis_memo 0 66 rfl 80 (.sym 1) rows full rows_checked folded
end BidiscBohr.Certificate.FrozenPhase.Memo80N66Sym1
