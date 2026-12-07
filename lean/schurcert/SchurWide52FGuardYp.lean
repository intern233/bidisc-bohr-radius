import SchurWide52FastData
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.SchurCert.Whole.Mode52
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2000
private theorem eR : isum (fun i => (bits (gap*i):Int)*ypFastLR i) 66=ypFastEval := rfl
private theorem eC : isum (fun i => (bits (width*i):Int)*ypFastHC i) 66=ypFastEval := rfl
private theorem gb : (0:Nat)<0x2000000000000000000000000000000000000000000000000000000000000000 ∧ 2*0x2000000000000000000000000000000000000000000000000000000000000000<bits width ∧ ypValue<bits (gap*n) := by decide +kernel
private theorem gr : allUpTo (fun i => decide (ypRows i<bits (width*n) ∧ ypRows i &&& (0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff*geoLow)=ypRows i ∧ ypFastHigh i<bits (gap*n))) 66=true := rfl
theorem ypFastOK : wordOK yp=true := by
  simp only [wordOK,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨gb,gr⟩,eR⟩,eC⟩
end BidiscBohr.SchurCert.Whole.Mode52
