import SchurWide16Data
import SchurSourceArithmetic
import RawDegreeGroup1
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode16
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem rawC12 : rawCoupled c (rawDiff true z16) 12=true := rfl
theorem rawC13 : rawCoupled c (rawDiff true z16) 13=true := rfl
theorem rawC14 : rawCoupled c (rawDiff true z16) 14=true := rfl
theorem rawC15 : rawCoupled c (rawDiff true z16) 15=true := rfl
theorem rawC16 : rawCoupled c (rawDiff true z16) 16=true := rfl
theorem rawC17 : rawCoupled c (rawDiff true z16) 17=true := rfl
end BidiscBohr.SchurCert.Whole.Mode16
