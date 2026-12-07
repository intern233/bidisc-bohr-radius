import SchurWide45Data
import SchurSourceArithmetic
import RawDegreeGroup5
import SchurMidGroup5
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode45
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 33 (fun i => (pFirst45Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 35 (fun i => (qFirst45Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 64 BidiscBohr.SchurCert.Frozen.mid45Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode45
