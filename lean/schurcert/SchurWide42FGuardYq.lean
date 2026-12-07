import SchurWide42FastData
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.SchurCert.Whole.Mode42
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2000
private theorem eR : isum (fun i => (bits (gap*i):Int)*yqFastLR i) 66=yqFastEval := rfl
private theorem eC : isum (fun i => (bits (width*i):Int)*yqFastHC i) 66=yqFastEval := rfl
private theorem gb : (0:Nat)<0x1000000000000000000000000000000000000000000000000000000000000000 ∧ 2*0x1000000000000000000000000000000000000000000000000000000000000000<bits width ∧ yqValue<bits (gap*n) := by decide +kernel
private theorem gr : allUpTo (fun i => decide (yqRows i<bits (width*n) ∧ yqRows i &&& (0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff*geoLow)=yqRows i ∧ yqFastHigh i<bits (gap*n))) 66=true := rfl
theorem yqFastOK : wordOK yq=true := by
  simp only [wordOK,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨gb,gr⟩,eR⟩,eC⟩
end BidiscBohr.SchurCert.Whole.Mode42
