import SchurWide29FastData
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.SchurCert.Whole.Mode29
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2000
private theorem e1 : roundDen 7*midFastEval - (roundCoeff 7*(aFastEval+bFastEval)+roundCoefU 7*quadFastEval)*(2:Int)^76 = lossFastEval + ((0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int)-roundDen 7/2)*unitGrid := rfl
private theorem e2 : lossFastEval+complementFastEval=(roundDen 7-(0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int)-(0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int))*unitGrid := rfl
theorem fRound : roundCheck packet 7=true := decide_eq_true ⟨e1,e2⟩
theorem fSize : limitOK packet 7=true := rfl
end BidiscBohr.SchurCert.Whole.Mode29
