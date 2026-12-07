import SchurWide36FastData
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.SchurCert.Whole.Mode36
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2000
private theorem eR : isum (fun i => (bits (gap*i):Int)*xqFastLR i) 66=xqFastEval := rfl
private theorem eC : isum (fun i => (bits (width*i):Int)*xqFastHC i) 66=xqFastEval := rfl
private theorem gb : (0:Nat)<0x20000000000000000000000000000000000000000000000000000000 ∧ 2*0x20000000000000000000000000000000000000000000000000000000<bits width ∧ xqValue<bits (gap*n) := by decide +kernel
private theorem gr : allUpTo (fun i => decide (xqRows i<bits (width*n) ∧ xqRows i &&& (0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffff*geoLow)=xqRows i ∧ xqFastHigh i<bits (gap*n))) 66=true := rfl
theorem xqFastOK : wordOK xq=true := by
  simp only [wordOK,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨gb,gr⟩,eR⟩,eC⟩
end BidiscBohr.SchurCert.Whole.Mode36
