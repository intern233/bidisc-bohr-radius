import WholeCube080FastRawCheck
import WholeCube080Final
import FastSourceCubeSound
open scoped ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.WholeCube080
open Frozen KernelMatrix
theorem original_submitted_cube : (originalCube true 39).PosDef :=
  original_cube_from_four_rows true 39 allRows raws candidate_words
    (fun i hi => of_decide_eq_true ((allUpTo_spec _ _).mp original_words i hi))
    ((allUpTo_spec _ _).mp every_row) encoded_posDef
end BidiscBohr.Certificate.WholeCube080
