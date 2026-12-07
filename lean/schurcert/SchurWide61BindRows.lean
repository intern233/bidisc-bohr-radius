import SchurWide61Data
import SchurSourceArithmetic
import RawDegreeGroup6
import SchurMidGroup6
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode61
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem aSource : sourceRowOK a 32 (fun i => (pFirst61Rows[i]?).getD 0)=true := rfl
theorem bSource : sourceRowOK b 34 (fun i => (qFirst61Rows[i]?).getD 0)=true := rfl
theorem midSource : sourceRowOK mid 62 BidiscBohr.SchurCert.Frozen.mid61Rows=true := rfl
end BidiscBohr.SchurCert.Whole.Mode61
