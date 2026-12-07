import SchurWide01FastData
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.SchurCert.Whole.Mode01
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2000
private theorem eR : isum (fun i => (bits (gap*i):Int)*rpFastLR i) 66=rpFastEval := rfl
private theorem eC : isum (fun i => (bits (width*i):Int)*rpFastHC i) 66=rpFastEval := rfl
private theorem gb : (0:Nat)<0x100000000000 ∧ 2*0x100000000000<bits width ∧ rpValue<bits (gap*n) := by decide +kernel
private theorem gr : allUpTo (fun i => decide (rpRows i<bits (width*n) ∧ rpRows i &&& (0x1fffffffffff*geoLow)=rpRows i ∧ rpFastHigh i<bits (gap*n))) 66=true := rfl
theorem rpFastOK : wordOK rp=true := by
  simp only [wordOK,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨gb,gr⟩,eR⟩,eC⟩
end BidiscBohr.SchurCert.Whole.Mode01
