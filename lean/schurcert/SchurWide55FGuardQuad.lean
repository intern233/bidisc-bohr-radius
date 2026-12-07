import SchurWide55FastData
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.SchurCert.Whole.Mode55
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2000
private theorem eR : isum (fun i => (bits (gap*i):Int)*quadFastLR i) 66=quadFastEval := rfl
private theorem eC : isum (fun i => (bits (width*i):Int)*quadFastHC i) 66=quadFastEval := rfl
private theorem gb : (0:Nat)<0x1000000000000000000000000000000000000000000000000000000000000000000000000000 ∧ 2*0x1000000000000000000000000000000000000000000000000000000000000000000000000000<bits width ∧ quadValue<bits (gap*n) := by decide +kernel
private theorem gr : allUpTo (fun i => decide (quadRows i<bits (width*n) ∧ quadRows i &&& (0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff*geoLow)=quadRows i ∧ quadFastHigh i<bits (gap*n))) 66=true := rfl
theorem quadFastOK : wordOK quad=true := by
  simp only [wordOK,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨gb,gr⟩,eR⟩,eC⟩
end BidiscBohr.SchurCert.Whole.Mode55
