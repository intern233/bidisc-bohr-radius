import SchurWide46Data
import SchurSourceArithmetic
import RawDegreeGroup5
import SchurMidGroup5
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode46
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 33 (fun i => (pFirst46Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 35 (fun i => (qFirst46Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 64 BidiscBohr.SchurCert.Frozen.mid46Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode46
