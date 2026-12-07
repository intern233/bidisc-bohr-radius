import SchurWide02FastData
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.SchurCert.Whole.Mode02
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2000
private theorem e1 : roundDen 2*midFastEval - (roundCoeff 2*(aFastEval+bFastEval)+roundCoefU 2*quadFastEval)*(2:Int)^76 = lossFastEval + ((0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int)-roundDen 2/2)*unitGrid := rfl
private theorem e2 : lossFastEval+complementFastEval=(roundDen 2-(0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int)-(0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int))*unitGrid := rfl
theorem fRound : roundCheck packet 2=true := decide_eq_true ⟨e1,e2⟩
theorem fSize : limitOK packet 2=true := rfl
end BidiscBohr.SchurCert.Whole.Mode02
