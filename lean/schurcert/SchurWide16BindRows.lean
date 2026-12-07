import SchurWide16Data
import SchurSourceArithmetic
import RawDegreeGroup1
import SchurMidGroup1
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode16
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 40 (fun i => (pFirst16Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 40 (fun i => (qFirst16Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 68 BidiscBohr.SchurCert.Frozen.mid16Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode16
