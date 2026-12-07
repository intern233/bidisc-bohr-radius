import Lean.Elab.Term
open Lean Elab Term
/-- A compact spelling of a numeral with zero padding between input digits.
The elaborator returns a natural number literal. It creates no proof terms. -/
elab "paddedWord" b:num w:num z:num : term => do
  let fromBits := b.getNat
  let toBits := w.getNat
  let mut raw := z.getNat
  let mut result := 0
  for i in [:66] do
    result := result + ((raw % (1 <<< fromBits)) <<< (i*toBits))
    raw := raw >>> fromBits
  return mkNatLit result
