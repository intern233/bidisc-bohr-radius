import SchurWide20Data
import SchurSourceArithmetic
import RawDegreeGroup2
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode20
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem rawC00 : rawCoupled c (rawDiff true z20) 0=true := rfl
theorem rawC01 : rawCoupled c (rawDiff true z20) 1=true := rfl
theorem rawC02 : rawCoupled c (rawDiff true z20) 2=true := rfl
theorem rawC03 : rawCoupled c (rawDiff true z20) 3=true := rfl
theorem rawC04 : rawCoupled c (rawDiff true z20) 4=true := rfl
theorem rawC05 : rawCoupled c (rawDiff true z20) 5=true := rfl
end BidiscBohr.SchurCert.Whole.Mode20
