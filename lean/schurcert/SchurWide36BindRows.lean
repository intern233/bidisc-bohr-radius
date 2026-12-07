import SchurWide36Data
import SchurSourceArithmetic
import RawDegreeGroup4
import SchurMidGroup4
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode36
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 34 (fun i => (pFirst36Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 37 (fun i => (qFirst36Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 65 BidiscBohr.SchurCert.Frozen.mid36Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode36
