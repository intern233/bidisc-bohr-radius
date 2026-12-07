import SchurWide58FastData
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.SchurCert.Whole.Mode58
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2000
private theorem e1 : roundDen 10*midFastEval - (roundCoeff 10*(aFastEval+bFastEval)+roundCoefU 10*quadFastEval)*(2:Int)^76 = lossFastEval + ((0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int)-roundDen 10/2)*unitGrid := rfl
private theorem e2 : lossFastEval+complementFastEval=(roundDen 10-(0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int)-(0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int))*unitGrid := rfl
theorem fRound : roundCheck packet 10=true := decide_eq_true ⟨e1,e2⟩
theorem fSize : limitOK packet 10=true := rfl
end BidiscBohr.SchurCert.Whole.Mode58
