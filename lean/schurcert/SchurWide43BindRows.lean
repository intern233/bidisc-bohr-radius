import SchurWide43Data
import SchurSourceArithmetic
import RawDegreeGroup4
import SchurMidGroup4
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode43
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 33 (fun i => (pFirst43Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 36 (fun i => (qFirst43Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 64 BidiscBohr.SchurCert.Frozen.mid43Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode43
