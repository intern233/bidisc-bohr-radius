import AxisRawData16
import LayerData16
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Bohr135.Axis.Raw.Batch16
theorem stat0_valid : checkStats ⟨444884701618183536291872768,445489164527990850879225856⟩ (controls[0]?.getD #[]) stat0 := by decide +kernel
theorem stat1_valid : checkStats ⟨445489164527990850879225856,446093627437798165466578944⟩ (controls[1]?.getD #[]) stat1 := by decide +kernel
theorem stat2_valid : checkStats ⟨446093627437798165466578944,446698090347605480053932032⟩ (controls[2]?.getD #[]) stat2 := by decide +kernel
theorem stat3_valid : checkStats ⟨446698090347605480053932032,447302553257412794641285120⟩ (controls[3]?.getD #[]) stat3 := by decide +kernel
theorem stat4_valid : checkStats ⟨447302553257412794641285120,447604784712316451934961664⟩ (controls[4]?.getD #[]) stat4 := by decide +kernel
theorem stat5_valid : checkStats ⟨447604784712316451934961664,447907016167220109228638208⟩ (controls[5]?.getD #[]) stat5 := by decide +kernel
theorem stat6_valid : checkStats ⟨447907016167220109228638208,448209247622123766522314752⟩ (controls[6]?.getD #[]) stat6 := by decide +kernel
theorem stat7_valid : checkStats ⟨448209247622123766522314752,448511479077027423815991296⟩ (controls[7]?.getD #[]) stat7 := by decide +kernel
theorem stat8_valid : checkStats ⟨448511479077027423815991296,448813710531931081109667840⟩ (controls[8]?.getD #[]) stat8 := by decide +kernel
theorem stat9_valid : checkStats ⟨448813710531931081109667840,449115941986834738403344384⟩ (controls[9]?.getD #[]) stat9 := by decide +kernel
theorem stat10_valid : checkStats ⟨449115941986834738403344384,449418173441738395697020928⟩ (controls[10]?.getD #[]) stat10 := by decide +kernel
theorem stat11_valid : checkStats ⟨449418173441738395697020928,449720404896642052990697472⟩ (controls[11]?.getD #[]) stat11 := by decide +kernel
theorem stat12_valid : checkStats ⟨449720404896642052990697472,450022636351545710284374016⟩ (controls[12]?.getD #[]) stat12 := by decide +kernel
theorem stat13_valid : checkStats ⟨450022636351545710284374016,450324867806449367578050560⟩ (controls[13]?.getD #[]) stat13 := by decide +kernel
theorem stat14_valid : checkStats ⟨450324867806449367578050560,450627099261353024871727104⟩ (controls[14]?.getD #[]) stat14 := by decide +kernel
theorem stat15_valid : checkStats ⟨450627099261353024871727104,450929330716256682165403648⟩ (controls[15]?.getD #[]) stat15 := by decide +kernel
theorem stat16_valid : checkStats ⟨450929330716256682165403648,451231562171160339459080192⟩ (controls[16]?.getD #[]) stat16 := by decide +kernel
theorem stat17_valid : checkStats ⟨451231562171160339459080192,451533793626063996752756736⟩ (controls[17]?.getD #[]) stat17 := by decide +kernel
theorem stat18_valid : checkStats ⟨451533793626063996752756736,451836025080967654046433280⟩ (controls[18]?.getD #[]) stat18 := by decide +kernel
theorem stat19_valid : checkStats ⟨451836025080967654046433280,452138256535871311340109824⟩ (controls[19]?.getD #[]) stat19 := by decide +kernel
#print axioms stat19_valid
end Bohr135.Axis.Raw.Batch16
