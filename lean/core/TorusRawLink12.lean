import TorusCell12Raw
import TorusRawAxisRight
import TorusRawAxisLeft
namespace BidiscBohr.ChartNumerics.Link12
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def entry (l i j : Nat) := BidiscBohr.TorusCertificate.TorusCell12Raw.digit i (4*j+l)
theorem eq0 : pack C (fun i => pack B (entry 0 i) 25 0) 25 0 = expansion 0 2 2 Right.big Left.small := by decide +kernel
theorem eq1 : pack C (fun i => pack B (entry 1 i) 25 0) 25 0 = expansion 1 2 2 Right.big Left.small := by decide +kernel
theorem eq2 : pack C (fun i => pack B (entry 2 i) 25 0) 25 0 = expansion 2 2 2 Right.big Left.small := by decide +kernel
theorem eq3 : pack C (fun i => pack B (entry 3 i) 25 0) 25 0 = expansion 3 2 2 Right.big Left.small := by decide +kernel
end BidiscBohr.ChartNumerics.Link12
