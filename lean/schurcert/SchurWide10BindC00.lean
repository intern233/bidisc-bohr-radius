import SchurWide10Data
import SchurSourceArithmetic
import RawDegreeGroup1
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode10
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem rawC00 : rawCoupled c (rawDiff true z10) 0=true := rfl
theorem rawC01 : rawCoupled c (rawDiff true z10) 1=true := rfl
theorem rawC02 : rawCoupled c (rawDiff true z10) 2=true := rfl
theorem rawC03 : rawCoupled c (rawDiff true z10) 3=true := rfl
theorem rawC04 : rawCoupled c (rawDiff true z10) 4=true := rfl
theorem rawC05 : rawCoupled c (rawDiff true z10) 5=true := rfl
end BidiscBohr.SchurCert.Whole.Mode10
