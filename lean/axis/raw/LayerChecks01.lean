import AxisRawData01
import LayerData01
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Bohr135.Axis.Raw.Batch01
theorem stat0_valid : checkStats ⟨299813603264428035327131648,304649306542886552025956352⟩ (controls[0]?.getD #[]) stat0 := by decide +kernel
theorem stat1_valid : checkStats ⟨304649306542886552025956352,309485009821345068724781056⟩ (controls[1]?.getD #[]) stat1 := by decide +kernel
theorem stat2_valid : checkStats ⟨309485009821345068724781056,314320713099803585423605760⟩ (controls[2]?.getD #[]) stat2 := by decide +kernel
theorem stat3_valid : checkStats ⟨314320713099803585423605760,319156416378262102122430464⟩ (controls[3]?.getD #[]) stat3 := by decide +kernel
theorem stat4_valid : checkStats ⟨319156416378262102122430464,323992119656720618821255168⟩ (controls[4]?.getD #[]) stat4 := by decide +kernel
theorem stat5_valid : checkStats ⟨323992119656720618821255168,328827822935179135520079872⟩ (controls[5]?.getD #[]) stat5 := by decide +kernel
theorem stat6_valid : checkStats ⟨328827822935179135520079872,331245674574408393869492224⟩ (controls[6]?.getD #[]) stat6 := by decide +kernel
theorem stat7_valid : checkStats ⟨331245674574408393869492224,333663526213637652218904576⟩ (controls[7]?.getD #[]) stat7 := by decide +kernel
theorem stat8_valid : checkStats ⟨333663526213637652218904576,336081377852866910568316928⟩ (controls[8]?.getD #[]) stat8 := by decide +kernel
theorem stat9_valid : checkStats ⟨336081377852866910568316928,338499229492096168917729280⟩ (controls[9]?.getD #[]) stat9 := by decide +kernel
theorem stat10_valid : checkStats ⟨338499229492096168917729280,340917081131325427267141632⟩ (controls[10]?.getD #[]) stat10 := by decide +kernel
theorem stat11_valid : checkStats ⟨340917081131325427267141632,343334932770554685616553984⟩ (controls[11]?.getD #[]) stat11 := by decide +kernel
theorem stat12_valid : checkStats ⟨343334932770554685616553984,345752784409783943965966336⟩ (controls[12]?.getD #[]) stat12 := by decide +kernel
theorem stat13_valid : checkStats ⟨345752784409783943965966336,348170636049013202315378688⟩ (controls[13]?.getD #[]) stat13 := by decide +kernel
theorem stat14_valid : checkStats ⟨348170636049013202315378688,350588487688242460664791040⟩ (controls[14]?.getD #[]) stat14 := by decide +kernel
theorem stat15_valid : checkStats ⟨350588487688242460664791040,353006339327471719014203392⟩ (controls[15]?.getD #[]) stat15 := by decide +kernel
theorem stat16_valid : checkStats ⟨353006339327471719014203392,355424190966700977363615744⟩ (controls[16]?.getD #[]) stat16 := by decide +kernel
theorem stat17_valid : checkStats ⟨355424190966700977363615744,357842042605930235713028096⟩ (controls[17]?.getD #[]) stat17 := by decide +kernel
theorem stat18_valid : checkStats ⟨357842042605930235713028096,359050968425544864887734272⟩ (controls[18]?.getD #[]) stat18 := by decide +kernel
theorem stat19_valid : checkStats ⟨359050968425544864887734272,360259894245159494062440448⟩ (controls[19]?.getD #[]) stat19 := by decide +kernel
#print axioms stat19_valid
end Bohr135.Axis.Raw.Batch01
