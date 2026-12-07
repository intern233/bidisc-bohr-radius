import AxisRawData02
import LayerData02
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Bohr135.Axis.Raw.Batch02
theorem stat0_valid : checkStats ⟨360259894245159494062440448,361468820064774123237146624⟩ (controls[0]?.getD #[]) stat0 := by decide +kernel
theorem stat1_valid : checkStats ⟨361468820064774123237146624,362677745884388752411852800⟩ (controls[1]?.getD #[]) stat1 := by decide +kernel
theorem stat2_valid : checkStats ⟨362677745884388752411852800,363886671704003381586558976⟩ (controls[2]?.getD #[]) stat2 := by decide +kernel
theorem stat3_valid : checkStats ⟨363886671704003381586558976,365095597523618010761265152⟩ (controls[3]?.getD #[]) stat3 := by decide +kernel
theorem stat4_valid : checkStats ⟨365095597523618010761265152,366304523343232639935971328⟩ (controls[4]?.getD #[]) stat4 := by decide +kernel
theorem stat5_valid : checkStats ⟨366304523343232639935971328,367513449162847269110677504⟩ (controls[5]?.getD #[]) stat5 := by decide +kernel
theorem stat6_valid : checkStats ⟨367513449162847269110677504,368722374982461898285383680⟩ (controls[6]?.getD #[]) stat6 := by decide +kernel
theorem stat7_valid : checkStats ⟨368722374982461898285383680,369931300802076527460089856⟩ (controls[7]?.getD #[]) stat7 := by decide +kernel
theorem stat8_valid : checkStats ⟨369931300802076527460089856,371140226621691156634796032⟩ (controls[8]?.getD #[]) stat8 := by decide +kernel
theorem stat9_valid : checkStats ⟨371140226621691156634796032,372349152441305785809502208⟩ (controls[9]?.getD #[]) stat9 := by decide +kernel
theorem stat10_valid : checkStats ⟨372349152441305785809502208,373558078260920414984208384⟩ (controls[10]?.getD #[]) stat10 := by decide +kernel
theorem stat11_valid : checkStats ⟨373558078260920414984208384,374767004080535044158914560⟩ (controls[11]?.getD #[]) stat11 := by decide +kernel
theorem stat12_valid : checkStats ⟨374767004080535044158914560,375975929900149673333620736⟩ (controls[12]?.getD #[]) stat12 := by decide +kernel
theorem stat13_valid : checkStats ⟨375975929900149673333620736,377184855719764302508326912⟩ (controls[13]?.getD #[]) stat13 := by decide +kernel
theorem stat14_valid : checkStats ⟨377184855719764302508326912,378393781539378931683033088⟩ (controls[14]?.getD #[]) stat14 := by decide +kernel
theorem stat15_valid : checkStats ⟨378393781539378931683033088,379602707358993560857739264⟩ (controls[15]?.getD #[]) stat15 := by decide +kernel
theorem stat16_valid : checkStats ⟨379602707358993560857739264,380811633178608190032445440⟩ (controls[16]?.getD #[]) stat16 := by decide +kernel
theorem stat17_valid : checkStats ⟨380811633178608190032445440,381416096088415504619798528⟩ (controls[17]?.getD #[]) stat17 := by decide +kernel
theorem stat18_valid : checkStats ⟨381416096088415504619798528,382020558998222819207151616⟩ (controls[18]?.getD #[]) stat18 := by decide +kernel
theorem stat19_valid : checkStats ⟨382020558998222819207151616,382625021908030133794504704⟩ (controls[19]?.getD #[]) stat19 := by decide +kernel
#print axioms stat19_valid
end Bohr135.Axis.Raw.Batch02
