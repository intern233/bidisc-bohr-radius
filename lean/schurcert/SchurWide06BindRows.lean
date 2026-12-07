import SchurWide06Data
import SchurSourceArithmetic
import RawDegreeGroup0
import SchurMidGroup0
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode06
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 44 (fun i => (pFirst06Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 43 (fun i => (qFirst06Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 72 BidiscBohr.SchurCert.Frozen.mid06Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode06
