import WholeCube018FastRawCheck
import WholeCube018Final
import FastSourceCubeSound
open scoped ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.WholeCube018
open Frozen KernelMatrix
theorem original_submitted_cube : (originalCube true 8).PosDef :=
  original_cube_from_four_rows true 8 allRows raws candidate_words
    (fun i hi => of_decide_eq_true ((allUpTo_spec _ _).mp original_words i hi))
    ((allUpTo_spec _ _).mp every_row) encoded_posDef
end BidiscBohr.Certificate.WholeCube018
