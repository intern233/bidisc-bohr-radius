import SchurWide23Data
import SchurSourceArithmetic
import RawDegreeGroup2
import SchurMidGroup2
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode23
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 39 (fun i => (pFirst23Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 38 (fun i => (qFirst23Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 67 BidiscBohr.SchurCert.Frozen.mid23Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode23
