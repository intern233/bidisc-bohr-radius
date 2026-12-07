import SchurWide53Data
import SchurSourceArithmetic
import RawDegreeGroup5
import SchurMidGroup5
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode53
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 32 (fun i => (pFirst53Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 34 (fun i => (qFirst53Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 62 BidiscBohr.SchurCert.Frozen.mid53Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode53
