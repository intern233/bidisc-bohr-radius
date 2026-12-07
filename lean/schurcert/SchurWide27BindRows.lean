import SchurWide27Data
import SchurSourceArithmetic
import RawDegreeGroup3
import SchurMidGroup3
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode27
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 35 (fun i => (pFirst27Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 38 (fun i => (qFirst27Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 66 BidiscBohr.SchurCert.Frozen.mid27Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode27
