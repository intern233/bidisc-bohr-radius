import SchurWide38Data
import SchurSourceArithmetic
import RawDegreeGroup4
import SchurMidGroup4
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode38
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 33 (fun i => (pFirst38Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 37 (fun i => (qFirst38Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 65 BidiscBohr.SchurCert.Frozen.mid38Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode38
