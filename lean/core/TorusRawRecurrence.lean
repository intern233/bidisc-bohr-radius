import TorusRawAxisFull
import TorusRawAxisLeft
import TorusRawAxisRight
namespace BidiscBohr.ChartNumerics
def quadratic (p q r : Int) (i : Nat) := if i=0 then p else if i=1 then q else if i=2 then r else 0
def den (a b : Nat) := quadratic (1024+(a:Int)^2) (2*(1024+(a:Int)*b)) (1024+(b:Int)^2)
def realPart (a b : Nat) := quadratic (1024-(a:Int)^2) (2*(1024-(a:Int)*b)) (1024-(b:Int)^2)
def imagPart (a b : Nat) := quadratic (64*(a:Int)) (64*((a:Int)+b)) (64*(b:Int))
def convTerm (p q : Nat → Int) (k i : Nat) := if i≤k ∧ k-i≤24 then p i*q (k-i) else 0
def tripleConv (p q : Nat → Int) (k : Nat) := convTerm p q k 0 + convTerm p q k 1 + convTerm p q k 2
def recurrent (a b : Nat) (d : Nat → Nat → Int) (k h : Nat) : Bool :=
  let prevR := d (2*k)
  let prevI := d (2*k+1)
  let nextR := d (2*(k+1))
  let nextI := d (2*(k+1)+1)
  decide (tripleConv (den a b) nextR h=tripleConv (realPart a b) prevR h-tripleConv (imagPart a b) prevI h ∧
          tripleConv (den a b) nextI h=tripleConv (realPart a b) prevI h+tripleConv (imagPart a b) prevR h)
def baseOK (d : Nat → Nat → Int) (h : Nat) : Bool := decide (0<d 0 h ∧ d 1 h=0)
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem Full.start : ∀ i : Fin 25, baseOK Full.digit i = true := by decide +kernel
theorem Full.step : ∀ k : Fin 12, ∀ h : Fin 27, recurrent 0 32 Full.digit k h = true := by decide +kernel
theorem Left.start : ∀ i : Fin 25, baseOK Left.digit i = true := by decide +kernel
theorem Left.step : ∀ k : Fin 12, ∀ h : Fin 27, recurrent 0 16 Left.digit k h = true := by decide +kernel
theorem Right.start : ∀ i : Fin 25, baseOK Right.digit i = true := by decide +kernel
theorem Right.step : ∀ k : Fin 12, ∀ h : Fin 27, recurrent 16 32 Right.digit k h = true := by decide +kernel
#print axioms Right.step
end BidiscBohr.ChartNumerics
