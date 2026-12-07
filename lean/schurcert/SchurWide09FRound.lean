import SchurWide09FastData
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.SchurCert.Whole.Mode09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2000
private theorem e1 : roundDen 4*midFastEval - (roundCoeff 4*(aFastEval+bFastEval)+roundCoefU 4*quadFastEval)*(2:Int)^76 = lossFastEval + ((0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int)-roundDen 4/2)*unitGrid := rfl
private theorem e2 : lossFastEval+complementFastEval=(roundDen 4-(0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int)-(0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int))*unitGrid := rfl
theorem fRound : roundCheck packet 4=true := decide_eq_true ⟨e1,e2⟩
theorem fSize : limitOK packet 4=true := rfl
end BidiscBohr.SchurCert.Whole.Mode09
