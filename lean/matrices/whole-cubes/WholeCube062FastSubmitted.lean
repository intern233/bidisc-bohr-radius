import WholeCube062FastRawCheck
import WholeCube062Final
import FastSourceCubeSound
open scoped ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.WholeCube062
open Frozen KernelMatrix
theorem original_submitted_cube : (originalCube true 30).PosDef :=
  original_cube_from_four_rows true 30 allRows raws candidate_words
    (fun i hi => of_decide_eq_true ((allUpTo_spec _ _).mp original_words i hi))
    ((allUpTo_spec _ _).mp every_row) encoded_posDef
end BidiscBohr.Certificate.WholeCube062
