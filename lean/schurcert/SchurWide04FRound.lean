import SchurWide04FastData
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.SchurCert.Whole.Mode04
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2000
private theorem e1 : roundDen 3*midFastEval - (roundCoeff 3*(aFastEval+bFastEval)+roundCoefU 3*quadFastEval)*(2:Int)^76 = lossFastEval + ((0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int)-roundDen 3/2)*unitGrid := rfl
private theorem e2 : lossFastEval+complementFastEval=(roundDen 3-(0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int)-(0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int))*unitGrid := rfl
theorem fRound : roundCheck packet 3=true := decide_eq_true ⟨e1,e2⟩
theorem fSize : limitOK packet 3=true := rfl
end BidiscBohr.SchurCert.Whole.Mode04
