import SchurWide41Data
import SchurSourceArithmetic
import RawDegreeGroup4
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode41
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem rawC06 : rawCoupled c (rawDiff true z41) 6=true := rfl
theorem rawC07 : rawCoupled c (rawDiff true z41) 7=true := rfl
theorem rawC08 : rawCoupled c (rawDiff true z41) 8=true := rfl
theorem rawC09 : rawCoupled c (rawDiff true z41) 9=true := rfl
theorem rawC10 : rawCoupled c (rawDiff true z41) 10=true := rfl
theorem rawC11 : rawCoupled c (rawDiff true z41) 11=true := rfl
end BidiscBohr.SchurCert.Whole.Mode41
