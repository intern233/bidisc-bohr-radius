import SchurWide42Data
import SchurSourceArithmetic
import RawDegreeGroup4
import SchurMidGroup4
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode42
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 33 (fun i => (pFirst42Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 36 (fun i => (qFirst42Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 63 BidiscBohr.SchurCert.Frozen.mid42Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode42
