import SchurWide01FastData
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.SchurCert.Whole.Mode01
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2000
private theorem e : isum (fun i => aFastHC i*xpFastLR i) 66=(2:Int)^232*theDiagonal+rpFastEval := rfl
theorem fSolveP : solveCheck a xp rp=true := decide_eq_true e
end BidiscBohr.SchurCert.Whole.Mode01
