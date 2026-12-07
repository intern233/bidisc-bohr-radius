import SchurWide17FastData
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.SchurCert.Whole.Mode17
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2000
private theorem e1 : roundDen 5*midFastEval - (roundCoeff 5*(aFastEval+bFastEval)+roundCoefU 5*quadFastEval)*(2:Int)^76 = lossFastEval + ((0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int)-roundDen 5/2)*unitGrid := rfl
private theorem e2 : lossFastEval+complementFastEval=(roundDen 5-(0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int)-(0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int))*unitGrid := rfl
theorem fRound : roundCheck packet 5=true := decide_eq_true ⟨e1,e2⟩
theorem fSize : limitOK packet 5=true := rfl
end BidiscBohr.SchurCert.Whole.Mode17
