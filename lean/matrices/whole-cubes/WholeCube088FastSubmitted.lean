import WholeCube088FastRawCheck
import WholeCube088Final
import FastSourceCubeSound
open scoped ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.WholeCube088
open Frozen KernelMatrix
theorem original_submitted_cube : (originalCube true 43).PosDef :=
  original_cube_from_four_rows true 43 allRows raws candidate_words
    (fun i hi => of_decide_eq_true ((allUpTo_spec _ _).mp original_words i hi))
    ((allUpTo_spec _ _).mp every_row) encoded_posDef
end BidiscBohr.Certificate.WholeCube088
