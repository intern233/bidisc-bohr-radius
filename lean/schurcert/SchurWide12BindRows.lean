import SchurWide12Data
import SchurSourceArithmetic
import RawDegreeGroup1
import SchurMidGroup1
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode12
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 41 (fun i => (pFirst12Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 39 (fun i => (qFirst12Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 69 BidiscBohr.SchurCert.Frozen.mid12Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode12
