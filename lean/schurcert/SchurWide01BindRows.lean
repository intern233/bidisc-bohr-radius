import SchurWide01Data
import SchurSourceArithmetic
import RawDegreeGroup0
import SchurMidGroup0
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode01
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 45 (fun i => (pFirst01Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 45 (fun i => (qFirst01Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 73 BidiscBohr.SchurCert.Frozen.mid01Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode01
