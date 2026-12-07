import SchurWide29Data
import SchurSourceArithmetic
import RawDegreeGroup3
import SchurMidGroup3
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode29
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 35 (fun i => (pFirst29Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 38 (fun i => (qFirst29Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 66 BidiscBohr.SchurCert.Frozen.mid29Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode29
