import SchurWide35Data
import SchurSourceArithmetic
import RawDegreeGroup3
import SchurMidGroup3
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode35
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 34 (fun i => (pFirst35Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 37 (fun i => (qFirst35Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 65 BidiscBohr.SchurCert.Frozen.mid35Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode35
