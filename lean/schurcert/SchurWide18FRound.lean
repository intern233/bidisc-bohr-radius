import SchurWide18FastData
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.SchurCert.Whole.Mode18
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2000
private theorem e1 : roundDen 6*midFastEval - (roundCoeff 6*(aFastEval+bFastEval)+roundCoefU 6*quadFastEval)*(2:Int)^76 = lossFastEval + ((0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int)-roundDen 6/2)*unitGrid := rfl
private theorem e2 : lossFastEval+complementFastEval=(roundDen 6-(0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int)-(0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int))*unitGrid := rfl
theorem fRound : roundCheck packet 6=true := decide_eq_true ⟨e1,e2⟩
theorem fSize : limitOK packet 6=true := rfl
end BidiscBohr.SchurCert.Whole.Mode18
