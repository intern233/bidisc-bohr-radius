import SchurWide18Data
import SchurSourceArithmetic
import RawDegreeGroup2
import SchurMidGroup2
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode18
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 40 (fun i => (pFirst18Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 37 (fun i => (qFirst18Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 68 BidiscBohr.SchurCert.Frozen.mid18Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode18
