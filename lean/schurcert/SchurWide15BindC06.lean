import SchurWide15Data
import SchurSourceArithmetic
import RawDegreeGroup1
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode15
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem rawC06 : rawCoupled c (rawDiff true z15) 6=true := rfl
theorem rawC07 : rawCoupled c (rawDiff true z15) 7=true := rfl
theorem rawC08 : rawCoupled c (rawDiff true z15) 8=true := rfl
theorem rawC09 : rawCoupled c (rawDiff true z15) 9=true := rfl
theorem rawC10 : rawCoupled c (rawDiff true z15) 10=true := rfl
theorem rawC11 : rawCoupled c (rawDiff true z15) 11=true := rfl
end BidiscBohr.SchurCert.Whole.Mode15
