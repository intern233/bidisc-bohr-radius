import SchurWide04Data
import SchurSourceArithmetic
import RawDegreeGroup0
import SchurMidGroup0
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode04
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 42 (fun i => (pFirst04Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 44 (fun i => (qFirst04Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 72 BidiscBohr.SchurCert.Frozen.mid04Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode04
