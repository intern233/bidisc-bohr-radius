import SchurWide44Data
import SchurSourceArithmetic
import RawDegreeGroup4
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode44
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem rawC06 : rawCoupled c (rawDiff true z44) 6=true := rfl
theorem rawC07 : rawCoupled c (rawDiff true z44) 7=true := rfl
theorem rawC08 : rawCoupled c (rawDiff true z44) 8=true := rfl
theorem rawC09 : rawCoupled c (rawDiff true z44) 9=true := rfl
theorem rawC10 : rawCoupled c (rawDiff true z44) 10=true := rfl
theorem rawC11 : rawCoupled c (rawDiff true z44) 11=true := rfl
end BidiscBohr.SchurCert.Whole.Mode44
