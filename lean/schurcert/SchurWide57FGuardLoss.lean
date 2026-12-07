import SchurWide57FastData
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.SchurCert.Whole.Mode57
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2000
private theorem eR : isum (fun i => (bits (gap*i):Int)*lossFastLR i) 66=lossFastEval := rfl
private theorem eC : isum (fun i => (bits (width*i):Int)*lossFastHC i) 66=lossFastEval := rfl
private theorem gb : (0:Nat)<0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ∧ 2*0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000<bits width ∧ lossValue<bits (gap*n) := by decide +kernel
private theorem gr : allUpTo (fun i => decide (lossRows i<bits (width*n) ∧ lossRows i &&& (0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff*geoLow)=lossRows i ∧ lossFastHigh i<bits (gap*n))) 66=true := rfl
theorem lossFastOK : wordOK loss=true := by
  simp only [wordOK,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨gb,gr⟩,eR⟩,eC⟩
end BidiscBohr.SchurCert.Whole.Mode57
