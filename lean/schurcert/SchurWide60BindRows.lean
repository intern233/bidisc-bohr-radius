import SchurWide60Data
import SchurSourceArithmetic
import RawDegreeGroup6
import SchurMidGroup6
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode60
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 32 (fun i => (pFirst60Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 34 (fun i => (qFirst60Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 62 BidiscBohr.SchurCert.Frozen.mid60Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode60
