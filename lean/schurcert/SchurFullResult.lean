import SchurWide00FastFinal
import SchurWide01FastFinal
import SchurWide02FastFinal
import SchurWide03FastFinal
import SchurWide04FastFinal
import SchurWide05FastFinal
import SchurWide06FastFinal
import SchurWide07FastFinal
import SchurWide08FastFinal
import SchurWide09FastFinal
import SchurWide10FastFinal
import SchurWide11FastFinal
import SchurWide12FastFinal
import SchurWide13FastFinal
import SchurWide14FastFinal
import SchurWide15FastFinal
import SchurWide16FastFinal
import SchurWide17FastFinal
import SchurWide18FastFinal
import SchurWide19FastFinal
import SchurWide20FastFinal
import SchurWide21FastFinal
import SchurWide22FastFinal
import SchurWide23FastFinal
import SchurWide24FastFinal
import SchurWide25FastFinal
import SchurWide26FastFinal
import SchurWide27FastFinal
import SchurWide28FastFinal
import SchurWide29FastFinal
import SchurWide30FastFinal
import SchurWide31FastFinal
import SchurWide32FastFinal
import SchurWide33FastFinal
import SchurWide34FastFinal
import SchurWide35FastFinal
import SchurWide36FastFinal
import SchurWide37FastFinal
import SchurWide38FastFinal
import SchurWide39FastFinal
import SchurWide40FastFinal
import SchurWide41FastFinal
import SchurWide42FastFinal
import SchurWide43FastFinal
import SchurWide44FastFinal
import SchurWide45FastFinal
import SchurWide46FastFinal
import SchurWide47FastFinal
import SchurWide48FastFinal
import SchurWide49FastFinal
import SchurWide50FastFinal
import SchurWide51FastFinal
import SchurWide52FastFinal
import SchurWide53FastFinal
import SchurWide54FastFinal
import SchurWide55FastFinal
import SchurWide56FastFinal
import SchurWide57FastFinal
import SchurWide58FastFinal
import SchurWide59FastFinal
import SchurWide60FastFinal
import SchurWide61FastFinal
import SchurWide62FastFinal
import SchurFrozenNumeric
import SchurInvertibleOriginal
open Matrix Bidisc.CoeffGram BidiscBohr.Certificate.Frozen
noncomputable section
namespace BidiscBohr.SchurCert
theorem all_original_modes (k : Fin 63) : ∃ w : RowPacket, ModeFacts (degree (k.val+3)) (rawP true k) (rawQ true k) (rawDiff true (z k)) w ∧ ∀ i j : Fin 66,w.mid i j=mids k i j := by
  match k with
  | ⟨0,_⟩ => exact Whole.Mode00.certified
  | ⟨1,_⟩ => exact Whole.Mode01.certified
  | ⟨2,_⟩ => exact Whole.Mode02.certified
  | ⟨3,_⟩ => exact Whole.Mode03.certified
  | ⟨4,_⟩ => exact Whole.Mode04.certified
  | ⟨5,_⟩ => exact Whole.Mode05.certified
  | ⟨6,_⟩ => exact Whole.Mode06.certified
  | ⟨7,_⟩ => exact Whole.Mode07.certified
  | ⟨8,_⟩ => exact Whole.Mode08.certified
  | ⟨9,_⟩ => exact Whole.Mode09.certified
  | ⟨10,_⟩ => exact Whole.Mode10.certified
  | ⟨11,_⟩ => exact Whole.Mode11.certified
  | ⟨12,_⟩ => exact Whole.Mode12.certified
  | ⟨13,_⟩ => exact Whole.Mode13.certified
  | ⟨14,_⟩ => exact Whole.Mode14.certified
  | ⟨15,_⟩ => exact Whole.Mode15.certified
  | ⟨16,_⟩ => exact Whole.Mode16.certified
  | ⟨17,_⟩ => exact Whole.Mode17.certified
  | ⟨18,_⟩ => exact Whole.Mode18.certified
  | ⟨19,_⟩ => exact Whole.Mode19.certified
  | ⟨20,_⟩ => exact Whole.Mode20.certified
  | ⟨21,_⟩ => exact Whole.Mode21.certified
  | ⟨22,_⟩ => exact Whole.Mode22.certified
  | ⟨23,_⟩ => exact Whole.Mode23.certified
  | ⟨24,_⟩ => exact Whole.Mode24.certified
  | ⟨25,_⟩ => exact Whole.Mode25.certified
  | ⟨26,_⟩ => exact Whole.Mode26.certified
  | ⟨27,_⟩ => exact Whole.Mode27.certified
  | ⟨28,_⟩ => exact Whole.Mode28.certified
  | ⟨29,_⟩ => exact Whole.Mode29.certified
  | ⟨30,_⟩ => exact Whole.Mode30.certified
  | ⟨31,_⟩ => exact Whole.Mode31.certified
  | ⟨32,_⟩ => exact Whole.Mode32.certified
  | ⟨33,_⟩ => exact Whole.Mode33.certified
  | ⟨34,_⟩ => exact Whole.Mode34.certified
  | ⟨35,_⟩ => exact Whole.Mode35.certified
  | ⟨36,_⟩ => exact Whole.Mode36.certified
  | ⟨37,_⟩ => exact Whole.Mode37.certified
  | ⟨38,_⟩ => exact Whole.Mode38.certified
  | ⟨39,_⟩ => exact Whole.Mode39.certified
  | ⟨40,_⟩ => exact Whole.Mode40.certified
  | ⟨41,_⟩ => exact Whole.Mode41.certified
  | ⟨42,_⟩ => exact Whole.Mode42.certified
  | ⟨43,_⟩ => exact Whole.Mode43.certified
  | ⟨44,_⟩ => exact Whole.Mode44.certified
  | ⟨45,_⟩ => exact Whole.Mode45.certified
  | ⟨46,_⟩ => exact Whole.Mode46.certified
  | ⟨47,_⟩ => exact Whole.Mode47.certified
  | ⟨48,_⟩ => exact Whole.Mode48.certified
  | ⟨49,_⟩ => exact Whole.Mode49.certified
  | ⟨50,_⟩ => exact Whole.Mode50.certified
  | ⟨51,_⟩ => exact Whole.Mode51.certified
  | ⟨52,_⟩ => exact Whole.Mode52.certified
  | ⟨53,_⟩ => exact Whole.Mode53.certified
  | ⟨54,_⟩ => exact Whole.Mode54.certified
  | ⟨55,_⟩ => exact Whole.Mode55.certified
  | ⟨56,_⟩ => exact Whole.Mode56.certified
  | ⟨57,_⟩ => exact Whole.Mode57.certified
  | ⟨58,_⟩ => exact Whole.Mode58.certified
  | ⟨59,_⟩ => exact Whole.Mode59.certified
  | ⟨60,_⟩ => exact Whole.Mode60.certified
  | ⟨61,_⟩ => exact Whole.Mode61.certified
  | ⟨62,_⟩ => exact Whole.Mode62.certified
  | ⟨k+63,h⟩ => omega
theorem actual_B_enclosure (k : Fin 7) (i j : Fin 66) : ‖(trueB ⟨k.val,by omega⟩-frozenB k) i j‖<1/(2:ℝ)^50 := (checked_frozen_schur all_original_modes).1 k i j
theorem actual_M_enclosure (i j : Fin 66) : ‖(trueM-frozenM) i j‖<1/(2:ℝ)^50 := (checked_frozen_schur all_original_modes).2 i j
theorem actual_det_units (k : Fin 63) : IsUnit (matrixP true k).det ∧ IsUnit (matrixQ true k).det := by
  obtain ⟨w,F,_⟩ := all_original_modes k
  exact original_det_units k w F
#print axioms actual_B_enclosure
#print axioms actual_M_enclosure
#print axioms actual_det_units
end BidiscBohr.SchurCert
