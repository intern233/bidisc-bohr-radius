import SchurWide60Data
import SchurSourceArithmetic
import RawDegreeGroup6
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode60
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem rawC12 : rawCoupled c (rawDiff true z60) 12=true := rfl
theorem rawC13 : rawCoupled c (rawDiff true z60) 13=true := rfl
theorem rawC14 : rawCoupled c (rawDiff true z60) 14=true := rfl
theorem rawC15 : rawCoupled c (rawDiff true z60) 15=true := rfl
theorem rawC16 : rawCoupled c (rawDiff true z60) 16=true := rfl
theorem rawC17 : rawCoupled c (rawDiff true z60) 17=true := rfl
end BidiscBohr.SchurCert.Whole.Mode60
