import PureWeak
namespace BidiscBohr.PureCurve.Weak
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem w0 : checked 0 11 0 := by decide +kernel
private theorem w1 : checked 0 11 1 := by decide +kernel
private theorem w2 : checked 0 11 2 := by decide +kernel
private theorem w3 : checked 0 11 3 := by decide +kernel
private theorem w4 : checked 0 11 4 := by decide +kernel
private theorem w5 : checked 0 11 5 := by decide +kernel
theorem d0_11 (j : Fin 12) : checked 0 11 j := by
  by_cases h0 : j.val=0
  · rw [h0]
    exact w0
  by_cases h1 : j.val=1
  · rw [h1]
    exact w1
  by_cases h2 : j.val=2
  · rw [h2]
    exact w2
  by_cases h3 : j.val=3
  · rw [h3]
    exact w3
  by_cases h4 : j.val=4
  · rw [h4]
    exact w4
  by_cases h5 : j.val=5
  · rw [h5]
    exact w5
  by_cases h6 : j.val=6
  · rw [h6]
    exact mirror (k:=5) (by decide +kernel) w5
  by_cases h7 : j.val=7
  · rw [h7]
    exact mirror (k:=4) (by decide +kernel) w4
  by_cases h8 : j.val=8
  · rw [h8]
    exact mirror (k:=3) (by decide +kernel) w3
  by_cases h9 : j.val=9
  · rw [h9]
    exact mirror (k:=2) (by decide +kernel) w2
  by_cases h10 : j.val=10
  · rw [h10]
    exact mirror (k:=1) (by decide +kernel) w1
  have he : j.val=11 := by omega
  rw [he]
  exact mirror (k:=0) (by decide +kernel) w0
end BidiscBohr.PureCurve.Weak
