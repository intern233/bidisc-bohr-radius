import TorusCell17Raw
import TorusRawAxisFull
namespace BidiscBohr.ChartNumerics.Link17
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def entry (l i j : Nat) := BidiscBohr.TorusCertificate.TorusCell17Raw.digit i (4*j+l)
theorem eq0 : pack C (fun i => pack B (entry 0 i) 25 0) 25 0 = expansion 0 3 2 Full.big Full.small := by decide +kernel
theorem eq1 : pack C (fun i => pack B (entry 1 i) 25 0) 25 0 = expansion 1 3 2 Full.big Full.small := by decide +kernel
theorem eq2 : pack C (fun i => pack B (entry 2 i) 25 0) 25 0 = expansion 2 3 2 Full.big Full.small := by decide +kernel
theorem eq3 : pack C (fun i => pack B (entry 3 i) 25 0) 25 0 = expansion 3 3 2 Full.big Full.small := by decide +kernel
end BidiscBohr.ChartNumerics.Link17
