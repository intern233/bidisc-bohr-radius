import SchurWide48Data
import SchurSourceArithmetic
import RawDegreeGroup5
import SchurMidGroup5
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode48
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 33 (fun i => (pFirst48Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 35 (fun i => (qFirst48Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 63 BidiscBohr.SchurCert.Frozen.mid48Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode48
