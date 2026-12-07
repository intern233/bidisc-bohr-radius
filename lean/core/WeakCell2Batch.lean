import PureWeak
namespace BidiscBohr.PureCurve.Weak
set_option maxHeartbeats 0
set_option maxRecDepth 200000
private theorem w_2_0_0 : checked 2 0 0 := by decide +kernel
theorem d2_0 (j : Fin 1) : checked 2 0 j := by
  have he : j.val=0 := by omega
  rw [he]; exact w_2_0_0
private theorem w_2_1_0 : checked 2 1 0 := by decide +kernel
theorem d2_1 (j : Fin 2) : checked 2 1 j := by
  by_cases h0 : j.val=0
  · rw [h0]
    exact w_2_1_0
  have he : j.val=1 := by omega
  rw [he]
  exact mirror (k:=0) (by decide +kernel) w_2_1_0
private theorem w_2_2_0 : checked 2 2 0 := by decide +kernel
private theorem w_2_2_1 : checked 2 2 1 := by decide +kernel
theorem d2_2 (j : Fin 3) : checked 2 2 j := by
  by_cases h0 : j.val=0
  · rw [h0]
    exact w_2_2_0
  by_cases h1 : j.val=1
  · rw [h1]
    exact w_2_2_1
  have he : j.val=2 := by omega
  rw [he]
  exact mirror (k:=0) (by decide +kernel) w_2_2_0
private theorem w_2_3_0 : checked 2 3 0 := by decide +kernel
private theorem w_2_3_1 : checked 2 3 1 := by decide +kernel
theorem d2_3 (j : Fin 4) : checked 2 3 j := by
  by_cases h0 : j.val=0
  · rw [h0]
    exact w_2_3_0
  by_cases h1 : j.val=1
  · rw [h1]
    exact w_2_3_1
  by_cases h2 : j.val=2
  · rw [h2]
    exact mirror (k:=1) (by decide +kernel) w_2_3_1
  have he : j.val=3 := by omega
  rw [he]
  exact mirror (k:=0) (by decide +kernel) w_2_3_0
private theorem w_2_4_0 : checked 2 4 0 := by decide +kernel
private theorem w_2_4_1 : checked 2 4 1 := by decide +kernel
private theorem w_2_4_2 : checked 2 4 2 := by decide +kernel
theorem d2_4 (j : Fin 5) : checked 2 4 j := by
  by_cases h0 : j.val=0
  · rw [h0]
    exact w_2_4_0
  by_cases h1 : j.val=1
  · rw [h1]
    exact w_2_4_1
  by_cases h2 : j.val=2
  · rw [h2]
    exact w_2_4_2
  by_cases h3 : j.val=3
  · rw [h3]
    exact mirror (k:=1) (by decide +kernel) w_2_4_1
  have he : j.val=4 := by omega
  rw [he]
  exact mirror (k:=0) (by decide +kernel) w_2_4_0
private theorem w_2_5_0 : checked 2 5 0 := by decide +kernel
private theorem w_2_5_1 : checked 2 5 1 := by decide +kernel
private theorem w_2_5_2 : checked 2 5 2 := by decide +kernel
theorem d2_5 (j : Fin 6) : checked 2 5 j := by
  by_cases h0 : j.val=0
  · rw [h0]
    exact w_2_5_0
  by_cases h1 : j.val=1
  · rw [h1]
    exact w_2_5_1
  by_cases h2 : j.val=2
  · rw [h2]
    exact w_2_5_2
  by_cases h3 : j.val=3
  · rw [h3]
    exact mirror (k:=2) (by decide +kernel) w_2_5_2
  by_cases h4 : j.val=4
  · rw [h4]
    exact mirror (k:=1) (by decide +kernel) w_2_5_1
  have he : j.val=5 := by omega
  rw [he]
  exact mirror (k:=0) (by decide +kernel) w_2_5_0
private theorem w_2_6_0 : checked 2 6 0 := by decide +kernel
private theorem w_2_6_1 : checked 2 6 1 := by decide +kernel
private theorem w_2_6_2 : checked 2 6 2 := by decide +kernel
private theorem w_2_6_3 : checked 2 6 3 := by decide +kernel
theorem d2_6 (j : Fin 7) : checked 2 6 j := by
  by_cases h0 : j.val=0
  · rw [h0]
    exact w_2_6_0
  by_cases h1 : j.val=1
  · rw [h1]
    exact w_2_6_1
  by_cases h2 : j.val=2
  · rw [h2]
    exact w_2_6_2
  by_cases h3 : j.val=3
  · rw [h3]
    exact w_2_6_3
  by_cases h4 : j.val=4
  · rw [h4]
    exact mirror (k:=2) (by decide +kernel) w_2_6_2
  by_cases h5 : j.val=5
  · rw [h5]
    exact mirror (k:=1) (by decide +kernel) w_2_6_1
  have he : j.val=6 := by omega
  rw [he]
  exact mirror (k:=0) (by decide +kernel) w_2_6_0
private theorem w_2_7_0 : checked 2 7 0 := by decide +kernel
private theorem w_2_7_1 : checked 2 7 1 := by decide +kernel
private theorem w_2_7_2 : checked 2 7 2 := by decide +kernel
private theorem w_2_7_3 : checked 2 7 3 := by decide +kernel
theorem d2_7 (j : Fin 8) : checked 2 7 j := by
  by_cases h0 : j.val=0
  · rw [h0]
    exact w_2_7_0
  by_cases h1 : j.val=1
  · rw [h1]
    exact w_2_7_1
  by_cases h2 : j.val=2
  · rw [h2]
    exact w_2_7_2
  by_cases h3 : j.val=3
  · rw [h3]
    exact w_2_7_3
  by_cases h4 : j.val=4
  · rw [h4]
    exact mirror (k:=3) (by decide +kernel) w_2_7_3
  by_cases h5 : j.val=5
  · rw [h5]
    exact mirror (k:=2) (by decide +kernel) w_2_7_2
  by_cases h6 : j.val=6
  · rw [h6]
    exact mirror (k:=1) (by decide +kernel) w_2_7_1
  have he : j.val=7 := by omega
  rw [he]
  exact mirror (k:=0) (by decide +kernel) w_2_7_0
private theorem w_2_8_0 : checked 2 8 0 := by decide +kernel
private theorem w_2_8_1 : checked 2 8 1 := by decide +kernel
private theorem w_2_8_2 : checked 2 8 2 := by decide +kernel
private theorem w_2_8_3 : checked 2 8 3 := by decide +kernel
private theorem w_2_8_4 : checked 2 8 4 := by decide +kernel
theorem d2_8 (j : Fin 9) : checked 2 8 j := by
  by_cases h0 : j.val=0
  · rw [h0]
    exact w_2_8_0
  by_cases h1 : j.val=1
  · rw [h1]
    exact w_2_8_1
  by_cases h2 : j.val=2
  · rw [h2]
    exact w_2_8_2
  by_cases h3 : j.val=3
  · rw [h3]
    exact w_2_8_3
  by_cases h4 : j.val=4
  · rw [h4]
    exact w_2_8_4
  by_cases h5 : j.val=5
  · rw [h5]
    exact mirror (k:=3) (by decide +kernel) w_2_8_3
  by_cases h6 : j.val=6
  · rw [h6]
    exact mirror (k:=2) (by decide +kernel) w_2_8_2
  by_cases h7 : j.val=7
  · rw [h7]
    exact mirror (k:=1) (by decide +kernel) w_2_8_1
  have he : j.val=8 := by omega
  rw [he]
  exact mirror (k:=0) (by decide +kernel) w_2_8_0
private theorem w_2_9_0 : checked 2 9 0 := by decide +kernel
private theorem w_2_9_1 : checked 2 9 1 := by decide +kernel
private theorem w_2_9_2 : checked 2 9 2 := by decide +kernel
private theorem w_2_9_3 : checked 2 9 3 := by decide +kernel
private theorem w_2_9_4 : checked 2 9 4 := by decide +kernel
theorem d2_9 (j : Fin 10) : checked 2 9 j := by
  by_cases h0 : j.val=0
  · rw [h0]
    exact w_2_9_0
  by_cases h1 : j.val=1
  · rw [h1]
    exact w_2_9_1
  by_cases h2 : j.val=2
  · rw [h2]
    exact w_2_9_2
  by_cases h3 : j.val=3
  · rw [h3]
    exact w_2_9_3
  by_cases h4 : j.val=4
  · rw [h4]
    exact w_2_9_4
  by_cases h5 : j.val=5
  · rw [h5]
    exact mirror (k:=4) (by decide +kernel) w_2_9_4
  by_cases h6 : j.val=6
  · rw [h6]
    exact mirror (k:=3) (by decide +kernel) w_2_9_3
  by_cases h7 : j.val=7
  · rw [h7]
    exact mirror (k:=2) (by decide +kernel) w_2_9_2
  by_cases h8 : j.val=8
  · rw [h8]
    exact mirror (k:=1) (by decide +kernel) w_2_9_1
  have he : j.val=9 := by omega
  rw [he]
  exact mirror (k:=0) (by decide +kernel) w_2_9_0
private theorem w_2_10_0 : checked 2 10 0 := by decide +kernel
private theorem w_2_10_1 : checked 2 10 1 := by decide +kernel
private theorem w_2_10_2 : checked 2 10 2 := by decide +kernel
private theorem w_2_10_3 : checked 2 10 3 := by decide +kernel
private theorem w_2_10_4 : checked 2 10 4 := by decide +kernel
private theorem w_2_10_5 : checked 2 10 5 := by decide +kernel
theorem d2_10 (j : Fin 11) : checked 2 10 j := by
  by_cases h0 : j.val=0
  · rw [h0]
    exact w_2_10_0
  by_cases h1 : j.val=1
  · rw [h1]
    exact w_2_10_1
  by_cases h2 : j.val=2
  · rw [h2]
    exact w_2_10_2
  by_cases h3 : j.val=3
  · rw [h3]
    exact w_2_10_3
  by_cases h4 : j.val=4
  · rw [h4]
    exact w_2_10_4
  by_cases h5 : j.val=5
  · rw [h5]
    exact w_2_10_5
  by_cases h6 : j.val=6
  · rw [h6]
    exact mirror (k:=4) (by decide +kernel) w_2_10_4
  by_cases h7 : j.val=7
  · rw [h7]
    exact mirror (k:=3) (by decide +kernel) w_2_10_3
  by_cases h8 : j.val=8
  · rw [h8]
    exact mirror (k:=2) (by decide +kernel) w_2_10_2
  by_cases h9 : j.val=9
  · rw [h9]
    exact mirror (k:=1) (by decide +kernel) w_2_10_1
  have he : j.val=10 := by omega
  rw [he]
  exact mirror (k:=0) (by decide +kernel) w_2_10_0
private theorem w_2_11_0 : checked 2 11 0 := by decide +kernel
private theorem w_2_11_1 : checked 2 11 1 := by decide +kernel
private theorem w_2_11_2 : checked 2 11 2 := by decide +kernel
private theorem w_2_11_3 : checked 2 11 3 := by decide +kernel
private theorem w_2_11_4 : checked 2 11 4 := by decide +kernel
private theorem w_2_11_5 : checked 2 11 5 := by decide +kernel
theorem d2_11 (j : Fin 12) : checked 2 11 j := by
  by_cases h0 : j.val=0
  · rw [h0]
    exact w_2_11_0
  by_cases h1 : j.val=1
  · rw [h1]
    exact w_2_11_1
  by_cases h2 : j.val=2
  · rw [h2]
    exact w_2_11_2
  by_cases h3 : j.val=3
  · rw [h3]
    exact w_2_11_3
  by_cases h4 : j.val=4
  · rw [h4]
    exact w_2_11_4
  by_cases h5 : j.val=5
  · rw [h5]
    exact w_2_11_5
  by_cases h6 : j.val=6
  · rw [h6]
    exact mirror (k:=5) (by decide +kernel) w_2_11_5
  by_cases h7 : j.val=7
  · rw [h7]
    exact mirror (k:=4) (by decide +kernel) w_2_11_4
  by_cases h8 : j.val=8
  · rw [h8]
    exact mirror (k:=3) (by decide +kernel) w_2_11_3
  by_cases h9 : j.val=9
  · rw [h9]
    exact mirror (k:=2) (by decide +kernel) w_2_11_2
  by_cases h10 : j.val=10
  · rw [h10]
    exact mirror (k:=1) (by decide +kernel) w_2_11_1
  have he : j.val=11 := by omega
  rw [he]
  exact mirror (k:=0) (by decide +kernel) w_2_11_0
end BidiscBohr.PureCurve.Weak
