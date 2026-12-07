import SchurWide26FastData
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.SchurCert.Whole.Mode26
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2000
private theorem e : isum (fun i => bFastHC i*xqFastLR i) 66=(2:Int)^232*theDiagonal+rqFastEval := rfl
theorem fSolveQ : solveCheck b xq rq=true := decide_eq_true e
end BidiscBohr.SchurCert.Whole.Mode26
