import SchurWide48Data
import SchurSourceArithmetic
import RawDegreeGroup5
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode48
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem rawC06 : rawCoupled c (rawDiff true z48) 6=true := rfl
theorem rawC07 : rawCoupled c (rawDiff true z48) 7=true := rfl
theorem rawC08 : rawCoupled c (rawDiff true z48) 8=true := rfl
theorem rawC09 : rawCoupled c (rawDiff true z48) 9=true := rfl
theorem rawC10 : rawCoupled c (rawDiff true z48) 10=true := rfl
theorem rawC11 : rawCoupled c (rawDiff true z48) 11=true := rfl
end BidiscBohr.SchurCert.Whole.Mode48
