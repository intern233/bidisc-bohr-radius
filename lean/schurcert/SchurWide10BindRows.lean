import SchurWide10Data
import SchurSourceArithmetic
import RawDegreeGroup1
import SchurMidGroup1
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode10
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 41 (fun i => (pFirst10Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 42 (fun i => (qFirst10Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 70 BidiscBohr.SchurCert.Frozen.mid10Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode10
