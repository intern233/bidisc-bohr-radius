import TorusCell14Raw
import TorusRawAxisFull
namespace BidiscBohr.ChartNumerics.Link14
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def entry (l i j : Nat) := BidiscBohr.TorusCertificate.TorusCell14Raw.digit i (4*j+l)
theorem eq0 : pack C (fun i => pack B (entry 0 i) 25 0) 25 0 = expansion 0 2 3 Full.big Full.small := by decide +kernel
theorem eq1 : pack C (fun i => pack B (entry 1 i) 25 0) 25 0 = expansion 1 2 3 Full.big Full.small := by decide +kernel
theorem eq2 : pack C (fun i => pack B (entry 2 i) 25 0) 25 0 = expansion 2 2 3 Full.big Full.small := by decide +kernel
theorem eq3 : pack C (fun i => pack B (entry 3 i) 25 0) 25 0 = expansion 3 2 3 Full.big Full.small := by decide +kernel
end BidiscBohr.ChartNumerics.Link14
