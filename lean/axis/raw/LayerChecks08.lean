import AxisRawData08
import LayerData08
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Bohr135.Axis.Raw.Batch08
theorem stat0_valid : checkStats ⟨415114903310173292864733184,415266019037625121511571456⟩ (controls[0]?.getD #[]) stat0 := by decide +kernel
theorem stat1_valid : checkStats ⟨415266019037625121511571456,415417134765076950158409728⟩ (controls[1]?.getD #[]) stat1 := by decide +kernel
theorem stat2_valid : checkStats ⟨415417134765076950158409728,415568250492528778805248000⟩ (controls[2]?.getD #[]) stat2 := by decide +kernel
theorem stat3_valid : checkStats ⟨415568250492528778805248000,415719366219980607452086272⟩ (controls[3]?.getD #[]) stat3 := by decide +kernel
theorem stat4_valid : checkStats ⟨415719366219980607452086272,415870481947432436098924544⟩ (controls[4]?.getD #[]) stat4 := by decide +kernel
theorem stat5_valid : checkStats ⟨415870481947432436098924544,416021597674884264745762816⟩ (controls[5]?.getD #[]) stat5 := by decide +kernel
theorem stat6_valid : checkStats ⟨416021597674884264745762816,416172713402336093392601088⟩ (controls[6]?.getD #[]) stat6 := by decide +kernel
theorem stat7_valid : checkStats ⟨416172713402336093392601088,416323829129787922039439360⟩ (controls[7]?.getD #[]) stat7 := by decide +kernel
theorem stat8_valid : checkStats ⟨416323829129787922039439360,416474944857239750686277632⟩ (controls[8]?.getD #[]) stat8 := by decide +kernel
theorem stat9_valid : checkStats ⟨416474944857239750686277632,416626060584691579333115904⟩ (controls[9]?.getD #[]) stat9 := by decide +kernel
theorem stat10_valid : checkStats ⟨416626060584691579333115904,416777176312143407979954176⟩ (controls[10]?.getD #[]) stat10 := by decide +kernel
theorem stat11_valid : checkStats ⟨416777176312143407979954176,416928292039595236626792448⟩ (controls[11]?.getD #[]) stat11 := by decide +kernel
theorem stat12_valid : checkStats ⟨416928292039595236626792448,417079407767047065273630720⟩ (controls[12]?.getD #[]) stat12 := by decide +kernel
theorem stat13_valid : checkStats ⟨417079407767047065273630720,417230523494498893920468992⟩ (controls[13]?.getD #[]) stat13 := by decide +kernel
theorem stat14_valid : checkStats ⟨417230523494498893920468992,417381639221950722567307264⟩ (controls[14]?.getD #[]) stat14 := by decide +kernel
theorem stat15_valid : checkStats ⟨417381639221950722567307264,417532754949402551214145536⟩ (controls[15]?.getD #[]) stat15 := by decide +kernel
theorem stat16_valid : checkStats ⟨417532754949402551214145536,417683870676854379860983808⟩ (controls[16]?.getD #[]) stat16 := by decide +kernel
theorem stat17_valid : checkStats ⟨417683870676854379860983808,417834986404306208507822080⟩ (controls[17]?.getD #[]) stat17 := by decide +kernel
theorem stat18_valid : checkStats ⟨417834986404306208507822080,417986102131758037154660352⟩ (controls[18]?.getD #[]) stat18 := by decide +kernel
theorem stat19_valid : checkStats ⟨417986102131758037154660352,418137217859209865801498624⟩ (controls[19]?.getD #[]) stat19 := by decide +kernel
#print axioms stat19_valid
end Bohr135.Axis.Raw.Batch08
