import SchurWide48FastData
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.SchurCert.Whole.Mode48
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2000
private theorem e1 : roundDen 9*midFastEval - (roundCoeff 9*(aFastEval+bFastEval)+roundCoefU 9*quadFastEval)*(2:Int)^76 = lossFastEval + ((0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int)-roundDen 9/2)*unitGrid := rfl
private theorem e2 : lossFastEval+complementFastEval=(roundDen 9-(0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int)-(0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int))*unitGrid := rfl
theorem fRound : roundCheck packet 9=true := decide_eq_true ⟨e1,e2⟩
theorem fSize : limitOK packet 9=true := rfl
end BidiscBohr.SchurCert.Whole.Mode48
