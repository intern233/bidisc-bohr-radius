import SchurWide51FastData
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.SchurCert.Whole.Mode51
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2000
private theorem et : isum (fun i => (bits (gap*i):Int)*cFastLC i) 66=ctFastEval := rfl
private theorem eyp : isum (fun i => xpFastHC i*cFastLR i) 66=ypFastEval := rfl
private theorem eyq : isum (fun i => xqFastHC i*ctFastLR i) 66=yqFastEval := rfl
private theorem eqd : isum (fun i => cFastHC i*yqFastLR i) 66+isum (fun i => ctFastHC i*ypFastLR i) 66=quadFastEval := rfl
theorem fQuad : quadCheck packet=true := decide_eq_true ⟨et,eyp,eyq,eqd⟩
end BidiscBohr.SchurCert.Whole.Mode51
