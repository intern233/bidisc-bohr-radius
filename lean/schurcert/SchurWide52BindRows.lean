import SchurWide52Data
import SchurSourceArithmetic
import RawDegreeGroup5
import SchurMidGroup5
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode52
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 32 (fun i => (pFirst52Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 34 (fun i => (qFirst52Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 62 BidiscBohr.SchurCert.Frozen.mid52Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode52
