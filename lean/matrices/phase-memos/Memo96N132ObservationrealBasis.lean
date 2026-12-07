import Memo96N132ObservationrealChecked
import PhaseMemoSound
namespace BidiscBohr.Certificate.FrozenPhase.Memo96N132Observationreal
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
theorem from_dyadic_inputs : full=basisGrid 132 0 true false (.observationReal) ((2:Int)^12768) ((2:Int)^96) :=
  doubled_basis_memo 0 66 rfl 96 (.observationReal) false rows native full rows_checked folded block_value
end BidiscBohr.Certificate.FrozenPhase.Memo96N132Observationreal
