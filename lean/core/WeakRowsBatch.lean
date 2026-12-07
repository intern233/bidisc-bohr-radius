import PureWeak
namespace BidiscBohr.PureCurve.Weak
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem row0 : ∀j : Fin 1, rowOK tab 0 j := by decide +kernel
theorem row1 : ∀j : Fin 2, rowOK tab 1 j := by decide +kernel
theorem row2 : ∀j : Fin 3, rowOK tab 2 j := by decide +kernel
theorem row3 : ∀j : Fin 4, rowOK tab 3 j := by decide +kernel
theorem row4 : ∀j : Fin 5, rowOK tab 4 j := by decide +kernel
theorem row5 : ∀j : Fin 6, rowOK tab 5 j := by decide +kernel
theorem row6 : ∀j : Fin 7, rowOK tab 6 j := by decide +kernel
theorem row7 : ∀j : Fin 8, rowOK tab 7 j := by decide +kernel
theorem row8 : ∀j : Fin 9, rowOK tab 8 j := by decide +kernel
theorem row9 : ∀j : Fin 10, rowOK tab 9 j := by decide +kernel
theorem row10 : ∀j : Fin 11, rowOK tab 10 j := by decide +kernel
theorem row11 : ∀j : Fin 12, rowOK tab 11 j := by decide +kernel
end BidiscBohr.PureCurve.Weak
