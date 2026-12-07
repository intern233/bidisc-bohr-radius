import SchurWide33FastData
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.SchurCert.Whole.Mode33
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2000
private theorem e1 : roundDen 8*midFastEval - (roundCoeff 8*(aFastEval+bFastEval)+roundCoefU 8*quadFastEval)*(2:Int)^76 = lossFastEval + ((0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int)-roundDen 8/2)*unitGrid := rfl
private theorem e2 : lossFastEval+complementFastEval=(roundDen 8-(0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int)-(0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int))*unitGrid := rfl
theorem fRound : roundCheck packet 8=true := decide_eq_true ⟨e1,e2⟩
theorem fSize : limitOK packet 8=true := rfl
end BidiscBohr.SchurCert.Whole.Mode33
