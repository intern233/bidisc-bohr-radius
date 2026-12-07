import SchurWide55FastData
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.SchurCert.Whole.Mode55
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2000
private theorem eR : isum (fun i => (bits (gap*i):Int)*complementFastLR i) 66=complementFastEval := rfl
private theorem eC : isum (fun i => (bits (width*i):Int)*complementFastHC i) 66=complementFastEval := rfl
private theorem gb : (0:Nat)<0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ∧ 2*0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000<bits width ∧ complementValue<bits (gap*n) := by decide +kernel
private theorem gr : allUpTo (fun i => decide (complementRows i<bits (width*n) ∧ complementRows i &&& (0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff*geoLow)=complementRows i ∧ complementFastHigh i<bits (gap*n))) 66=true := rfl
theorem complementFastOK : wordOK complement=true := by
  simp only [wordOK,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨gb,gr⟩,eR⟩,eC⟩
end BidiscBohr.SchurCert.Whole.Mode55
