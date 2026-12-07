import SchurWide03Data
import SchurSourceArithmetic
import RawDegreeGroup0
import SchurMidGroup0
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode03
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 43 (fun i => (pFirst03Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 43 (fun i => (qFirst03Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 71 BidiscBohr.SchurCert.Frozen.mid03Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode03
