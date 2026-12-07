import WholeCube028FastRawCheck
import WholeCube028Final
import FastSourceCubeSound
open scoped ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.WholeCube028
open Frozen KernelMatrix
theorem original_submitted_cube : (originalCube true 13).PosDef :=
  original_cube_from_four_rows true 13 allRows raws candidate_words
    (fun i hi => of_decide_eq_true ((allUpTo_spec _ _).mp original_words i hi))
    ((allUpTo_spec _ _).mp every_row) encoded_posDef
end BidiscBohr.Certificate.WholeCube028
