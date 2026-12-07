import SchurWide13Data
import SchurSourceArithmetic
import RawDegreeGroup1
import SchurMidGroup1
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode13
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 39 (fun i => (pFirst13Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 40 (fun i => (qFirst13Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 68 BidiscBohr.SchurCert.Frozen.mid13Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode13
