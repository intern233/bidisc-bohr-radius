import WholeCube078FastRawCheck
import WholeCube078Final
import FastSourceCubeSound
open scoped ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.WholeCube078
open Frozen KernelMatrix
theorem original_submitted_cube : (originalCube true 38).PosDef :=
  original_cube_from_four_rows true 38 allRows raws candidate_words
    (fun i hi => of_decide_eq_true ((allUpTo_spec _ _).mp original_words i hi))
    ((allUpTo_spec _ _).mp every_row) encoded_posDef
end BidiscBohr.Certificate.WholeCube078
