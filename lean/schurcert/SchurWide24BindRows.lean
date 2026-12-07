import SchurWide24Data
import SchurSourceArithmetic
import RawDegreeGroup2
import SchurMidGroup2
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode24
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 41 (fun i => (pFirst24Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 38 (fun i => (qFirst24Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 69 BidiscBohr.SchurCert.Frozen.mid24Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode24
