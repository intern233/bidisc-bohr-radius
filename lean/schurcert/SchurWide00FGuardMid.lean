import SchurWide00FastData
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.SchurCert.Whole.Mode00
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2000
private theorem eR : isum (fun i => (bits (gap*i):Int)*midFastLR i) 66=midFastEval := rfl
private theorem eC : isum (fun i => (bits (width*i):Int)*midFastHC i) 66=midFastEval := rfl
private theorem gb : (0:Nat)<0x1000000000000000000 ∧ 2*0x1000000000000000000<bits width ∧ midValue<bits (gap*n) := by decide +kernel
private theorem gr : allUpTo (fun i => decide (midRows i<bits (width*n) ∧ midRows i &&& (0x1ffffffffffffffffff*geoLow)=midRows i ∧ midFastHigh i<bits (gap*n))) 66=true := rfl
theorem midFastOK : wordOK mid=true := by
  simp only [wordOK,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨gb,gr⟩,eR⟩,eC⟩
end BidiscBohr.SchurCert.Whole.Mode00
