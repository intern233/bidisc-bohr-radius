import WholeCube028Check
import WholeShape
open scoped MatrixOrder ComplexOrder
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.Certificate.WholeCube028
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3000000
/-- Whole original integer matrix with its exact signed radix coding. -/
theorem encoded_posDef : (complexify (wholeTable (2^(w*(n+1))) (2^w) wholeA ao n)).PosDef := by
  apply accelerated_word_sound (s:=scale) (δ:=delta) wholeA b c ao.toNat bo.toNat co.toNat
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bounds
  · exact gram_identity
#print axioms encoded_posDef
end BidiscBohr.Certificate.WholeCube028
