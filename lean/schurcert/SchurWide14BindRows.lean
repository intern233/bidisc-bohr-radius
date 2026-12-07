import SchurWide14Data
import SchurSourceArithmetic
import RawDegreeGroup1
import SchurMidGroup1
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode14
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 40 (fun i => (pFirst14Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 40 (fun i => (qFirst14Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 68 BidiscBohr.SchurCert.Frozen.mid14Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode14
