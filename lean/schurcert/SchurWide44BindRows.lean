import SchurWide44Data
import SchurSourceArithmetic
import RawDegreeGroup4
import SchurMidGroup4
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode44
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 33 (fun i => (pFirst44Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 36 (fun i => (qFirst44Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 64 BidiscBohr.SchurCert.Frozen.mid44Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode44
