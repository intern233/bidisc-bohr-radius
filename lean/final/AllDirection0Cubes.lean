import WholeCube000Submitted
import WholeCube002FastSubmitted
import WholeCube004FastSubmitted
import WholeCube006FastSubmitted
import WholeCube008FastSubmitted
import WholeCube010FastSubmitted
import WholeCube012FastSubmitted
import WholeCube014FastSubmitted
import WholeCube016FastSubmitted
import WholeCube018FastSubmitted
import WholeCube020FastSubmitted
import WholeCube022FastSubmitted
import WholeCube024FastSubmitted
import WholeCube026FastSubmitted
import WholeCube028FastSubmitted
import WholeCube030FastSubmitted
import WholeCube032FastSubmitted
import WholeCube034FastSubmitted
import WholeCube036FastSubmitted
import WholeCube038FastSubmitted
import WholeCube040FastSubmitted
import WholeCube042FastSubmitted
import WholeCube044FastSubmitted
import WholeCube046FastSubmitted
import WholeCube048FastSubmitted
import WholeCube050FastSubmitted
import WholeCube052FastSubmitted
import WholeCube054FastSubmitted
import WholeCube056FastSubmitted
import WholeCube058FastSubmitted
import WholeCube060FastSubmitted
import WholeCube062FastSubmitted
import WholeCube064FastSubmitted
import WholeCube066FastSubmitted
import WholeCube068FastSubmitted
import WholeCube070FastSubmitted
import WholeCube072FastSubmitted
import WholeCube074FastSubmitted
import WholeCube076FastSubmitted
import WholeCube078FastSubmitted
import WholeCube080FastSubmitted
import WholeCube082FastSubmitted
import WholeCube084FastSubmitted
import WholeCube086FastSubmitted
import WholeCube088FastSubmitted
import WholeCube090FastSubmitted
import WholeCube092FastSubmitted
import WholeCube094FastSubmitted
import WholeCube096FastSubmitted
import WholeCube098FastSubmitted
import WholeCube100FastSubmitted
import WholeCube102FastSubmitted
import WholeCube104FastSubmitted
import WholeCube106FastSubmitted
import WholeCube108FastSubmitted
import WholeCube110FastSubmitted
import WholeCube112FastSubmitted
import WholeCube114FastSubmitted
import WholeCube116FastSubmitted
import WholeCube118FastSubmitted
import WholeCube120FastSubmitted
import WholeCube122FastSubmitted
import WholeCube124FastSubmitted
import WholeCube126FastSubmitted
open scoped ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.Frozen
theorem verified_original_residual_dir0 : (originalResidual true).PosDef :=
  WholeCube000.original_submitted_residual
theorem all_original_cubes_dir0 (k : Fin 63) : (originalCube true k).PosDef := by
  match k with
  | ⟨0, _⟩ => exact WholeCube002.original_submitted_cube
  | ⟨1, _⟩ => exact WholeCube004.original_submitted_cube
  | ⟨2, _⟩ => exact WholeCube006.original_submitted_cube
  | ⟨3, _⟩ => exact WholeCube008.original_submitted_cube
  | ⟨4, _⟩ => exact WholeCube010.original_submitted_cube
  | ⟨5, _⟩ => exact WholeCube012.original_submitted_cube
  | ⟨6, _⟩ => exact WholeCube014.original_submitted_cube
  | ⟨7, _⟩ => exact WholeCube016.original_submitted_cube
  | ⟨8, _⟩ => exact WholeCube018.original_submitted_cube
  | ⟨9, _⟩ => exact WholeCube020.original_submitted_cube
  | ⟨10, _⟩ => exact WholeCube022.original_submitted_cube
  | ⟨11, _⟩ => exact WholeCube024.original_submitted_cube
  | ⟨12, _⟩ => exact WholeCube026.original_submitted_cube
  | ⟨13, _⟩ => exact WholeCube028.original_submitted_cube
  | ⟨14, _⟩ => exact WholeCube030.original_submitted_cube
  | ⟨15, _⟩ => exact WholeCube032.original_submitted_cube
  | ⟨16, _⟩ => exact WholeCube034.original_submitted_cube
  | ⟨17, _⟩ => exact WholeCube036.original_submitted_cube
  | ⟨18, _⟩ => exact WholeCube038.original_submitted_cube
  | ⟨19, _⟩ => exact WholeCube040.original_submitted_cube
  | ⟨20, _⟩ => exact WholeCube042.original_submitted_cube
  | ⟨21, _⟩ => exact WholeCube044.original_submitted_cube
  | ⟨22, _⟩ => exact WholeCube046.original_submitted_cube
  | ⟨23, _⟩ => exact WholeCube048.original_submitted_cube
  | ⟨24, _⟩ => exact WholeCube050.original_submitted_cube
  | ⟨25, _⟩ => exact WholeCube052.original_submitted_cube
  | ⟨26, _⟩ => exact WholeCube054.original_submitted_cube
  | ⟨27, _⟩ => exact WholeCube056.original_submitted_cube
  | ⟨28, _⟩ => exact WholeCube058.original_submitted_cube
  | ⟨29, _⟩ => exact WholeCube060.original_submitted_cube
  | ⟨30, _⟩ => exact WholeCube062.original_submitted_cube
  | ⟨31, _⟩ => exact WholeCube064.original_submitted_cube
  | ⟨32, _⟩ => exact WholeCube066.original_submitted_cube
  | ⟨33, _⟩ => exact WholeCube068.original_submitted_cube
  | ⟨34, _⟩ => exact WholeCube070.original_submitted_cube
  | ⟨35, _⟩ => exact WholeCube072.original_submitted_cube
  | ⟨36, _⟩ => exact WholeCube074.original_submitted_cube
  | ⟨37, _⟩ => exact WholeCube076.original_submitted_cube
  | ⟨38, _⟩ => exact WholeCube078.original_submitted_cube
  | ⟨39, _⟩ => exact WholeCube080.original_submitted_cube
  | ⟨40, _⟩ => exact WholeCube082.original_submitted_cube
  | ⟨41, _⟩ => exact WholeCube084.original_submitted_cube
  | ⟨42, _⟩ => exact WholeCube086.original_submitted_cube
  | ⟨43, _⟩ => exact WholeCube088.original_submitted_cube
  | ⟨44, _⟩ => exact WholeCube090.original_submitted_cube
  | ⟨45, _⟩ => exact WholeCube092.original_submitted_cube
  | ⟨46, _⟩ => exact WholeCube094.original_submitted_cube
  | ⟨47, _⟩ => exact WholeCube096.original_submitted_cube
  | ⟨48, _⟩ => exact WholeCube098.original_submitted_cube
  | ⟨49, _⟩ => exact WholeCube100.original_submitted_cube
  | ⟨50, _⟩ => exact WholeCube102.original_submitted_cube
  | ⟨51, _⟩ => exact WholeCube104.original_submitted_cube
  | ⟨52, _⟩ => exact WholeCube106.original_submitted_cube
  | ⟨53, _⟩ => exact WholeCube108.original_submitted_cube
  | ⟨54, _⟩ => exact WholeCube110.original_submitted_cube
  | ⟨55, _⟩ => exact WholeCube112.original_submitted_cube
  | ⟨56, _⟩ => exact WholeCube114.original_submitted_cube
  | ⟨57, _⟩ => exact WholeCube116.original_submitted_cube
  | ⟨58, _⟩ => exact WholeCube118.original_submitted_cube
  | ⟨59, _⟩ => exact WholeCube120.original_submitted_cube
  | ⟨60, _⟩ => exact WholeCube122.original_submitted_cube
  | ⟨61, _⟩ => exact WholeCube124.original_submitted_cube
  | ⟨62, _⟩ => exact WholeCube126.original_submitted_cube
  | ⟨k + 63, h⟩ => omega
#print axioms verified_original_residual_dir0
#print axioms all_original_cubes_dir0
end BidiscBohr.Certificate.Frozen
