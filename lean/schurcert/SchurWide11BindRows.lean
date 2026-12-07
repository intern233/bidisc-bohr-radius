import SchurWide11Data
import SchurSourceArithmetic
import RawDegreeGroup1
import SchurMidGroup1
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode11
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 43 (fun i => (pFirst11Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 41 (fun i => (qFirst11Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 71 BidiscBohr.SchurCert.Frozen.mid11Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode11
