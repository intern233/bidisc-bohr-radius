import PhaseVerticesGroup00
import PhaseVerticesGroup01
import PhaseVerticesGroup02
import PhaseVerticesGroup03
import PhaseVerticesGroup04
import PhaseVerticesGroup05
import PhaseVerticesGroup06
import PhaseVerticesGroup07
import PhaseVerticesGroup08
import PhaseVerticesGroup09
import PhaseVerticesGroup10
import PhaseVerticesGroup11
import PhaseVerticesGroup12
import PhaseVerticesGroup13
open scoped ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.FrozenPhase
theorem all_submitted_posSemidef (i : Fin 504) : (submittedPencil (originalRecipe i)).PosSemidef := by
  if h0 : i.val < 36 then exact group00_posSemidef i (by omega) h0
  else
  if h1 : i.val < 72 then exact group01_posSemidef i (by omega) h1
  else
  if h2 : i.val < 108 then exact group02_posSemidef i (by omega) h2
  else
  if h3 : i.val < 144 then exact group03_posSemidef i (by omega) h3
  else
  if h4 : i.val < 180 then exact group04_posSemidef i (by omega) h4
  else
  if h5 : i.val < 216 then exact group05_posSemidef i (by omega) h5
  else
  if h6 : i.val < 252 then exact group06_posSemidef i (by omega) h6
  else
  if h7 : i.val < 288 then exact group07_posSemidef i (by omega) h7
  else
  if h8 : i.val < 324 then exact group08_posSemidef i (by omega) h8
  else
  if h9 : i.val < 360 then exact group09_posSemidef i (by omega) h9
  else
  if h10 : i.val < 396 then exact group10_posSemidef i (by omega) h10
  else
  if h11 : i.val < 432 then exact group11_posSemidef i (by omega) h11
  else
  if h12 : i.val < 468 then exact group12_posSemidef i (by omega) h12
  else
  exact group13_posSemidef i (by omega) i.isLt
#print axioms all_submitted_posSemidef
end BidiscBohr.Certificate.FrozenPhase
