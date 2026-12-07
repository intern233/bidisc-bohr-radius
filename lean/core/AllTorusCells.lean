import TorusBernstein
import TorusCell00Raw
import TorusCell01Raw
import TorusCell02Raw
import TorusCell03Raw
import TorusCell04Raw
import TorusCell05Raw
import TorusCell06Raw
import TorusCell07Raw
import TorusCell08Raw
import TorusCell09Raw
import TorusCell10Raw
import TorusCell11Raw
import TorusCell12Raw
import TorusCell13Raw
import TorusCell14Raw
import TorusCell15Raw
import TorusCell16Raw
import TorusCell17Raw
import TorusCell18Raw
open scoped BigOperators ComplexOrder
namespace BidiscBohr.TorusCertificate
def readDigit : ℕ → ℕ → ℕ → ℤ
  | 0 => TorusCell00Raw.digit
  | 1 => TorusCell01Raw.digit
  | 2 => TorusCell02Raw.digit
  | 3 => TorusCell03Raw.digit
  | 4 => TorusCell04Raw.digit
  | 5 => TorusCell05Raw.digit
  | 6 => TorusCell06Raw.digit
  | 7 => TorusCell07Raw.digit
  | 8 => TorusCell08Raw.digit
  | 9 => TorusCell09Raw.digit
  | 10 => TorusCell10Raw.digit
  | 11 => TorusCell11Raw.digit
  | 12 => TorusCell12Raw.digit
  | 13 => TorusCell13Raw.digit
  | 14 => TorusCell14Raw.digit
  | 15 => TorusCell15Raw.digit
  | 16 => TorusCell16Raw.digit
  | 17 => TorusCell17Raw.digit
  | 18 => TorusCell18Raw.digit
  | _ => fun _ _ => 0
def chartControl (n i j : ℕ) : Control := ⟨readDigit n i (4*j),readDigit n i (4*j+1),readDigit n i (4*j+2),readDigit n i (4*j+3)⟩
theorem all_controls (n : Fin 19) (i j : Fin 25) : (chartControl n i j).valid = true := by
  fin_cases n
  · exact TorusCell00Raw.checked i j
  · exact TorusCell01Raw.checked i j
  · exact TorusCell02Raw.checked i j
  · exact TorusCell03Raw.checked i j
  · exact TorusCell04Raw.checked i j
  · exact TorusCell05Raw.checked i j
  · exact TorusCell06Raw.checked i j
  · exact TorusCell07Raw.checked i j
  · exact TorusCell08Raw.checked i j
  · exact TorusCell09Raw.checked i j
  · exact TorusCell10Raw.checked i j
  · exact TorusCell11Raw.checked i j
  · exact TorusCell12Raw.checked i j
  · exact TorusCell13Raw.checked i j
  · exact TorusCell14Raw.checked i j
  · exact TorusCell15Raw.checked i j
  · exact TorusCell16Raw.checked i j
  · exact TorusCell17Raw.checked i j
  · exact TorusCell18Raw.checked i j
theorem all_rectangles (n : Fin 19) {u v x y : ℝ} (hu : 0≤u) (hv : 0≤v) (hx : 0≤x) (hy : 0≤y) :
    (∑ i : Fin 25, ∑ j : Fin 25, (weight 24 u v i * weight 24 x y j) • (chartControl n i j).matrix).PosSemidef :=
  rectangle_psd (m:=24) (n:=24) (fun i j => chartControl n i j) (all_controls n) hu hv hx hy
#print axioms all_rectangles
end BidiscBohr.TorusCertificate
