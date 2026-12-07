import PureWeak
import WeakC0D0
import WeakC0D1
import WeakC0D2
import WeakC0D11
namespace BidiscBohr.PureCurve.Weak
set_option maxHeartbeats 0
set_option maxRecDepth 200000
private theorem w_0_3_0 : checked 0 3 0 := by decide +kernel
private theorem w_0_3_1 : checked 0 3 1 := by decide +kernel
theorem d0_3 (j : Fin 4) : checked 0 3 j := by
  by_cases h0 : j.val=0
  · rw [h0]
    exact w_0_3_0
  by_cases h1 : j.val=1
  · rw [h1]
    exact w_0_3_1
  by_cases h2 : j.val=2
  · rw [h2]
    exact mirror (k:=1) (by decide +kernel) w_0_3_1
  have he : j.val=3 := by omega
  rw [he]
  exact mirror (k:=0) (by decide +kernel) w_0_3_0
private theorem w_0_4_0 : checked 0 4 0 := by decide +kernel
private theorem w_0_4_1 : checked 0 4 1 := by decide +kernel
private theorem w_0_4_2 : checked 0 4 2 := by decide +kernel
theorem d0_4 (j : Fin 5) : checked 0 4 j := by
  by_cases h0 : j.val=0
  · rw [h0]
    exact w_0_4_0
  by_cases h1 : j.val=1
  · rw [h1]
    exact w_0_4_1
  by_cases h2 : j.val=2
  · rw [h2]
    exact w_0_4_2
  by_cases h3 : j.val=3
  · rw [h3]
    exact mirror (k:=1) (by decide +kernel) w_0_4_1
  have he : j.val=4 := by omega
  rw [he]
  exact mirror (k:=0) (by decide +kernel) w_0_4_0
private theorem w_0_5_0 : checked 0 5 0 := by decide +kernel
private theorem w_0_5_1 : checked 0 5 1 := by decide +kernel
private theorem w_0_5_2 : checked 0 5 2 := by decide +kernel
theorem d0_5 (j : Fin 6) : checked 0 5 j := by
  by_cases h0 : j.val=0
  · rw [h0]
    exact w_0_5_0
  by_cases h1 : j.val=1
  · rw [h1]
    exact w_0_5_1
  by_cases h2 : j.val=2
  · rw [h2]
    exact w_0_5_2
  by_cases h3 : j.val=3
  · rw [h3]
    exact mirror (k:=2) (by decide +kernel) w_0_5_2
  by_cases h4 : j.val=4
  · rw [h4]
    exact mirror (k:=1) (by decide +kernel) w_0_5_1
  have he : j.val=5 := by omega
  rw [he]
  exact mirror (k:=0) (by decide +kernel) w_0_5_0
private theorem w_0_6_0 : checked 0 6 0 := by decide +kernel
private theorem w_0_6_1 : checked 0 6 1 := by decide +kernel
private theorem w_0_6_2 : checked 0 6 2 := by decide +kernel
private theorem w_0_6_3 : checked 0 6 3 := by decide +kernel
theorem d0_6 (j : Fin 7) : checked 0 6 j := by
  by_cases h0 : j.val=0
  · rw [h0]
    exact w_0_6_0
  by_cases h1 : j.val=1
  · rw [h1]
    exact w_0_6_1
  by_cases h2 : j.val=2
  · rw [h2]
    exact w_0_6_2
  by_cases h3 : j.val=3
  · rw [h3]
    exact w_0_6_3
  by_cases h4 : j.val=4
  · rw [h4]
    exact mirror (k:=2) (by decide +kernel) w_0_6_2
  by_cases h5 : j.val=5
  · rw [h5]
    exact mirror (k:=1) (by decide +kernel) w_0_6_1
  have he : j.val=6 := by omega
  rw [he]
  exact mirror (k:=0) (by decide +kernel) w_0_6_0
private theorem w_0_7_0 : checked 0 7 0 := by decide +kernel
private theorem w_0_7_1 : checked 0 7 1 := by decide +kernel
private theorem w_0_7_2 : checked 0 7 2 := by decide +kernel
private theorem w_0_7_3 : checked 0 7 3 := by decide +kernel
theorem d0_7 (j : Fin 8) : checked 0 7 j := by
  by_cases h0 : j.val=0
  · rw [h0]
    exact w_0_7_0
  by_cases h1 : j.val=1
  · rw [h1]
    exact w_0_7_1
  by_cases h2 : j.val=2
  · rw [h2]
    exact w_0_7_2
  by_cases h3 : j.val=3
  · rw [h3]
    exact w_0_7_3
  by_cases h4 : j.val=4
  · rw [h4]
    exact mirror (k:=3) (by decide +kernel) w_0_7_3
  by_cases h5 : j.val=5
  · rw [h5]
    exact mirror (k:=2) (by decide +kernel) w_0_7_2
  by_cases h6 : j.val=6
  · rw [h6]
    exact mirror (k:=1) (by decide +kernel) w_0_7_1
  have he : j.val=7 := by omega
  rw [he]
  exact mirror (k:=0) (by decide +kernel) w_0_7_0
private theorem w_0_8_0 : checked 0 8 0 := by decide +kernel
private theorem w_0_8_1 : checked 0 8 1 := by decide +kernel
private theorem w_0_8_2 : checked 0 8 2 := by decide +kernel
private theorem w_0_8_3 : checked 0 8 3 := by decide +kernel
private theorem w_0_8_4 : checked 0 8 4 := by decide +kernel
theorem d0_8 (j : Fin 9) : checked 0 8 j := by
  by_cases h0 : j.val=0
  · rw [h0]
    exact w_0_8_0
  by_cases h1 : j.val=1
  · rw [h1]
    exact w_0_8_1
  by_cases h2 : j.val=2
  · rw [h2]
    exact w_0_8_2
  by_cases h3 : j.val=3
  · rw [h3]
    exact w_0_8_3
  by_cases h4 : j.val=4
  · rw [h4]
    exact w_0_8_4
  by_cases h5 : j.val=5
  · rw [h5]
    exact mirror (k:=3) (by decide +kernel) w_0_8_3
  by_cases h6 : j.val=6
  · rw [h6]
    exact mirror (k:=2) (by decide +kernel) w_0_8_2
  by_cases h7 : j.val=7
  · rw [h7]
    exact mirror (k:=1) (by decide +kernel) w_0_8_1
  have he : j.val=8 := by omega
  rw [he]
  exact mirror (k:=0) (by decide +kernel) w_0_8_0
private theorem w_0_9_0 : checked 0 9 0 := by decide +kernel
private theorem w_0_9_1 : checked 0 9 1 := by decide +kernel
private theorem w_0_9_2 : checked 0 9 2 := by decide +kernel
private theorem w_0_9_3 : checked 0 9 3 := by decide +kernel
private theorem w_0_9_4 : checked 0 9 4 := by decide +kernel
theorem d0_9 (j : Fin 10) : checked 0 9 j := by
  by_cases h0 : j.val=0
  · rw [h0]
    exact w_0_9_0
  by_cases h1 : j.val=1
  · rw [h1]
    exact w_0_9_1
  by_cases h2 : j.val=2
  · rw [h2]
    exact w_0_9_2
  by_cases h3 : j.val=3
  · rw [h3]
    exact w_0_9_3
  by_cases h4 : j.val=4
  · rw [h4]
    exact w_0_9_4
  by_cases h5 : j.val=5
  · rw [h5]
    exact mirror (k:=4) (by decide +kernel) w_0_9_4
  by_cases h6 : j.val=6
  · rw [h6]
    exact mirror (k:=3) (by decide +kernel) w_0_9_3
  by_cases h7 : j.val=7
  · rw [h7]
    exact mirror (k:=2) (by decide +kernel) w_0_9_2
  by_cases h8 : j.val=8
  · rw [h8]
    exact mirror (k:=1) (by decide +kernel) w_0_9_1
  have he : j.val=9 := by omega
  rw [he]
  exact mirror (k:=0) (by decide +kernel) w_0_9_0
private theorem w_0_10_0 : checked 0 10 0 := by decide +kernel
private theorem w_0_10_1 : checked 0 10 1 := by decide +kernel
private theorem w_0_10_2 : checked 0 10 2 := by decide +kernel
private theorem w_0_10_3 : checked 0 10 3 := by decide +kernel
private theorem w_0_10_4 : checked 0 10 4 := by decide +kernel
private theorem w_0_10_5 : checked 0 10 5 := by decide +kernel
theorem d0_10 (j : Fin 11) : checked 0 10 j := by
  by_cases h0 : j.val=0
  · rw [h0]
    exact w_0_10_0
  by_cases h1 : j.val=1
  · rw [h1]
    exact w_0_10_1
  by_cases h2 : j.val=2
  · rw [h2]
    exact w_0_10_2
  by_cases h3 : j.val=3
  · rw [h3]
    exact w_0_10_3
  by_cases h4 : j.val=4
  · rw [h4]
    exact w_0_10_4
  by_cases h5 : j.val=5
  · rw [h5]
    exact w_0_10_5
  by_cases h6 : j.val=6
  · rw [h6]
    exact mirror (k:=4) (by decide +kernel) w_0_10_4
  by_cases h7 : j.val=7
  · rw [h7]
    exact mirror (k:=3) (by decide +kernel) w_0_10_3
  by_cases h8 : j.val=8
  · rw [h8]
    exact mirror (k:=2) (by decide +kernel) w_0_10_2
  by_cases h9 : j.val=9
  · rw [h9]
    exact mirror (k:=1) (by decide +kernel) w_0_10_1
  have he : j.val=10 := by omega
  rw [he]
  exact mirror (k:=0) (by decide +kernel) w_0_10_0
end BidiscBohr.PureCurve.Weak
