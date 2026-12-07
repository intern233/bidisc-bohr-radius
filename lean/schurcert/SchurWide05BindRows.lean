import SchurWide05Data
import SchurSourceArithmetic
import RawDegreeGroup0
import SchurMidGroup0
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode05
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 43 (fun i => (pFirst05Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 44 (fun i => (qFirst05Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 72 BidiscBohr.SchurCert.Frozen.mid05Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode05
