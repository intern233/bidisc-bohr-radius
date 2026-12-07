import SchurWide08Data
import SchurSourceArithmetic
import RawDegreeGroup0
import SchurMidGroup0
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode08
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 41 (fun i => (pFirst08Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 42 (fun i => (qFirst08Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 70 BidiscBohr.SchurCert.Frozen.mid08Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode08
