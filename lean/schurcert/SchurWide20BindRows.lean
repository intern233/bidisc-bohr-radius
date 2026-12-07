import SchurWide20Data
import SchurSourceArithmetic
import RawDegreeGroup2
import SchurMidGroup2
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode20
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 38 (fun i => (pFirst20Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 39 (fun i => (qFirst20Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 67 BidiscBohr.SchurCert.Frozen.mid20Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode20
