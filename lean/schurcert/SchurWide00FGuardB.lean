import SchurWide00FastData
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.SchurCert.Whole.Mode00
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2000
private theorem eR : isum (fun i => (bits (gap*i):Int)*bFastLR i) 66=bFastEval := rfl
private theorem eC : isum (fun i => (bits (width*i):Int)*bFastHC i) 66=bFastEval := rfl
private theorem gb : (0:Nat)<0x100000000000 ∧ 2*0x100000000000<bits width ∧ bValue<bits (gap*n) := by decide +kernel
private theorem gr : allUpTo (fun i => decide (bRows i<bits (width*n) ∧ bRows i &&& (0x1fffffffffff*geoLow)=bRows i ∧ bFastHigh i<bits (gap*n))) 66=true := rfl
theorem bFastOK : wordOK b=true := by
  simp only [wordOK,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨gb,gr⟩,eR⟩,eC⟩
end BidiscBohr.SchurCert.Whole.Mode00
