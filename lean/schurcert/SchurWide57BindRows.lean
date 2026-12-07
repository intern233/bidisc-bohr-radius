import SchurWide57Data
import SchurSourceArithmetic
import RawDegreeGroup6
import SchurMidGroup6
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode57
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 32 (fun i => (pFirst57Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 34 (fun i => (qFirst57Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 62 BidiscBohr.SchurCert.Frozen.mid57Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode57
