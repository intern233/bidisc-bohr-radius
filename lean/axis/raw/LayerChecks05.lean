import AxisRawData05
import LayerData05
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Bohr135.Axis.Raw.Batch05
theorem stat0_valid : checkStats ⟨402270066476767857883480064,402572297931671515177156608⟩ (controls[0]?.getD #[]) stat0 := by decide +kernel
theorem stat1_valid : checkStats ⟨402572297931671515177156608,402874529386575172470833152⟩ (controls[1]?.getD #[]) stat1 := by decide +kernel
theorem stat2_valid : checkStats ⟨402874529386575172470833152,403176760841478829764509696⟩ (controls[2]?.getD #[]) stat2 := by decide +kernel
theorem stat3_valid : checkStats ⟨403176760841478829764509696,403478992296382487058186240⟩ (controls[3]?.getD #[]) stat3 := by decide +kernel
theorem stat4_valid : checkStats ⟨403478992296382487058186240,403781223751286144351862784⟩ (controls[4]?.getD #[]) stat4 := by decide +kernel
theorem stat5_valid : checkStats ⟨403781223751286144351862784,404083455206189801645539328⟩ (controls[5]?.getD #[]) stat5 := by decide +kernel
theorem stat6_valid : checkStats ⟨404083455206189801645539328,404385686661093458939215872⟩ (controls[6]?.getD #[]) stat6 := by decide +kernel
theorem stat7_valid : checkStats ⟨404385686661093458939215872,404687918115997116232892416⟩ (controls[7]?.getD #[]) stat7 := by decide +kernel
theorem stat8_valid : checkStats ⟨404687918115997116232892416,404990149570900773526568960⟩ (controls[8]?.getD #[]) stat8 := by decide +kernel
theorem stat9_valid : checkStats ⟨404990149570900773526568960,405292381025804430820245504⟩ (controls[9]?.getD #[]) stat9 := by decide +kernel
theorem stat10_valid : checkStats ⟨405292381025804430820245504,405594612480708088113922048⟩ (controls[10]?.getD #[]) stat10 := by decide +kernel
theorem stat11_valid : checkStats ⟨405594612480708088113922048,405896843935611745407598592⟩ (controls[11]?.getD #[]) stat11 := by decide +kernel
theorem stat12_valid : checkStats ⟨405896843935611745407598592,406199075390515402701275136⟩ (controls[12]?.getD #[]) stat12 := by decide +kernel
theorem stat13_valid : checkStats ⟨406199075390515402701275136,406501306845419059994951680⟩ (controls[13]?.getD #[]) stat13 := by decide +kernel
theorem stat14_valid : checkStats ⟨406501306845419059994951680,406803538300322717288628224⟩ (controls[14]?.getD #[]) stat14 := by decide +kernel
theorem stat15_valid : checkStats ⟨406803538300322717288628224,407105769755226374582304768⟩ (controls[15]?.getD #[]) stat15 := by decide +kernel
theorem stat16_valid : checkStats ⟨407105769755226374582304768,407408001210130031875981312⟩ (controls[16]?.getD #[]) stat16 := by decide +kernel
theorem stat17_valid : checkStats ⟨407408001210130031875981312,407710232665033689169657856⟩ (controls[17]?.getD #[]) stat17 := by decide +kernel
theorem stat18_valid : checkStats ⟨407710232665033689169657856,408012464119937346463334400⟩ (controls[18]?.getD #[]) stat18 := by decide +kernel
theorem stat19_valid : checkStats ⟨408012464119937346463334400,408314695574841003757010944⟩ (controls[19]?.getD #[]) stat19 := by decide +kernel
#print axioms stat19_valid
end Bohr135.Axis.Raw.Batch05
