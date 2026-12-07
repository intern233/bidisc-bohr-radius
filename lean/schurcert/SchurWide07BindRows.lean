import SchurWide07Data
import SchurSourceArithmetic
import RawDegreeGroup0
import SchurMidGroup0
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode07
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 42 (fun i => (pFirst07Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 41 (fun i => (qFirst07Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 70 BidiscBohr.SchurCert.Frozen.mid07Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode07
