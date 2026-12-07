import SchurWide21Data
import SchurSourceArithmetic
import RawDegreeGroup2
import SchurMidGroup2
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode21
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 38 (fun i => (pFirst21Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 38 (fun i => (qFirst21Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 66 BidiscBohr.SchurCert.Frozen.mid21Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode21
