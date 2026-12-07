import SchurWide25Data
import SchurSourceArithmetic
import RawDegreeGroup2
import SchurMidGroup2
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode25
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 35 (fun i => (pFirst25Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 38 (fun i => (qFirst25Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 66 BidiscBohr.SchurCert.Frozen.mid25Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode25
