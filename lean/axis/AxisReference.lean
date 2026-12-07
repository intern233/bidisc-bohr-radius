import AxisRawReference
import AxisRawLink
namespace Bohr135.Axis.Input
def refRow : Row := ⟨440577221659963910643598255,440577221659963910643598256,0,0,0,0⟩
def refX : ℚ := 3558954454/10^10
theorem ref_valid : Valid refRow Raw.refGrid := from_raw refRow Raw.refGrid Raw.refValid
theorem ref_inside : (parameter refRow).Inside (refX:ℝ) := by
  norm_num [refRow,refX,parameter,Fixed.Inside,Fixed.S]
#print axioms ref_valid
end Bohr135.Axis.Input
