import SchurWide37Data
import SchurSourceArithmetic
import RawDegreeGroup4
import SchurMidGroup4
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode37
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 34 (fun i => (pFirst37Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 37 (fun i => (qFirst37Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 65 BidiscBohr.SchurCert.Frozen.mid37Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode37
